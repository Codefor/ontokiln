//! K15–K17. Translate the arithmetic and predicates. Require the exact
//! accumulator and allocation protocol and the critical call sites. This
//! does not translate the parser, allocator or recursive join implementation.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let core = "crates/compiler/src/v4_materialize/governed.rs";
    let budget = "crates/compiler/src/v4_materialize/governed/budget.rs";
    let plan = "crates/compiler/src/v4_materialize/governed/plan.rs";
    emit("frontierLimit (free : Nat) : Nat",tail(&body(core,"frontier_limit")),&[(parse_quote!(free),"free")]);
    emit("accessCost (probes rows : Nat) : Nat", tail(&body(core, "access_cost")),
        &[(parse_quote!(probes), "probes"),(parse_quote!(rows),"rows")]);
    emit("repeatCost (inputs step : Nat) : Nat", tail(&body(core, "repeat_cost")),
        &[(parse_quote!(inputs), "inputs"),(parse_quote!(step),"step")]);
    emit("hashWords (rows : Nat) : Nat",tail(&body(core,"hash_words")),&[(parse_quote!(rows),"rows")]);
    emit("room (used increment cap : Nat) : Bool",tail(&body(budget,"room")),
        &[(parse_quote!(used),"used"),(parse_quote!(increment),"increment"),(parse_quote!(cap),"cap")]);
    emit("useKey (index scan : Nat) : Bool",tail(&body(plan,"keyed")),
        &[(parse_quote!(index),"index"),(parse_quote!(scan),"scan")]);
    emit("preferHash (bind hash : Bool) (a b : Nat) : Bool",tail(&body(plan,"prefer_hash")),
        &[(parse_quote!(bind),"bind"),(parse_quote!(hash),"hash"),(parse_quote!(a),"a"),(parse_quote!(b),"b")]);

    fixed(budget, "Memory::charge", "{
        if !room(self.usage.work, amount, self.limit) {return Err(Stop::Work);}
        self.usage.work += amount;
        Ok(())
    }");
    fixed(budget,"Memory::check","{
        let used=self.cells.len() as u64 * 4;
        let bytes=words as u64 * 4;
        if !room(used,bytes,self.lease.bytes){return Err(Stop::Bytes);}
        self.usage.peak_bytes=used+bytes;
        Ok(())
    }");
    fixed(budget,"Memory::init","{
        self.check(words)?;
        self.charge(words as u64)?;
        self.cells.resize(words,u32::MAX);
        Ok(())
    }");
    fixed(budget,"Memory::push","{
        self.check(row.len())?;
        self.cells.extend_from_slice(row);
        Ok(())
    }");
    fixed(budget,"Lease::drop","{ self.pool.live.fetch_sub(self.bytes, Ordering::AcqRel); }");
    let loan=body(budget,"Governor::admit");
    Sites::new(&loan).sequence(parse_quote!({
        let bytes=forecast.reservation(choice,local);
        if !room(used, bytes, self.limit) { return Err(Stop::Busy); }
        match self.live.compare_exchange_weak(used,used+bytes,Ordering::AcqRel,Ordering::Acquire,) {
            Ok(_) => {
                let lease=Lease{pool:self,bytes};
                return Memory::new(lease,limits.work).map(|m|(choice,m));
            }
            Err(observed)=>used=observed,
        }
    }));
    let init=body(budget,"Memory::new");
    Sites::new(&init).sequence(parse_quote!({
        let words=usize::try_from(lease.bytes/4).map_err(|_| Stop::Allocation)?;
        cells.try_reserve_exact(words).map_err(|_| Stop::Allocation)?;
        if cells.capacity()!=words{return Err(Stop::Allocation);}
    }));
    let choose=body(plan,"Forecast::choose");
    Sites::new(&choose).sequence(parse_quote!({
        let available=limits.bytes.min(MAX_BYTES);
        let fits=|plan:&Plan|{room(0,plan.estimated_bytes,available)&&room(0,plan.work,limits.work)};
        let bind=fits(&self.bind);
        if let Some(other)=&self.hash && prefer_hash(bind,fits(other),self.bind.work,other.work){
            return Ok(Choice::Hash);
        }
        if bind{return Ok(Choice::Bind);}
    }));
    let step=body(plan,"Task::step");
    Sites::new(&step).sequence(parse_quote!({
        let each=access_cost(self.probes,fan);
        let use_key=index!=Access::Scan && keyed(each,n);
        let reads=if use_key {each}else{n};
        let work=multiply(parents,reads);
    }));
    let walk=body(core,"Execution::visit_pack");
    Sites::new(&walk).sequence(parse_quote!({
        self.memory.charge(1)?;
        self.memory.usage.physical_rows+=1;
        let (id,mut q)=rows.next().expect("full index prefix");
    }));
    let run=body(core,"Prepared::execute");
    Sites::new(&run).sequence(parse_quote!({
        if let Err(reason)=state.run(){
            return Err(Rejected{reason,plan:Some(choice),usage:state.memory.usage,});
        }
    }));
}
