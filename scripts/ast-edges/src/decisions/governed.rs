//! K15–K26. Translate the arithmetic and predicates. Require the exact
//! accumulator and allocation protocol and the critical call sites. This
//! does not translate the parser, allocator or recursive join implementation.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let core = "crates/compiler/src/v4_materialize/governed.rs";
    let budget = "crates/compiler/src/v4_materialize/governed/budget.rs";
    let plan = "crates/compiler/src/v4_materialize/governed/plan.rs";
    let reduction = "crates/compiler/src/v4_materialize/governed/reduction.rs";
    let predicate = "crates/compiler/src/v4_materialize/governed/predicate.rs";
    let sample = "crates/compiler/src/v4_materialize/governed/sample.rs";
    for (rust,lean) in [("both","trueAnd"),("either","falseAnd")] {
        emit(&format!("{lean} (a b : Bool) : Bool"),tail(&body(predicate,rust)),
            &[(parse_quote!(a),"a"),(parse_quote!(b),"b")]);
    }
    emit("evalCharge (nodes bindings : Nat) : Nat",tail(&body(predicate,"evaluation_cost")),
        &[(parse_quote!(nodes),"nodes"),(parse_quote!(bindings),"bindings")]);
    fixed(predicate,"Truth::and","{Self{yes:both(self.yes,other.yes), no:either(self.no,other.no),}}");
    fixed(predicate,"Truth::negate","{Self{yes:self.no,no:self.yes,}}");
    let evaluate=body(predicate,"Execution::passes");
    Sites::new(&evaluate).sequence(parse_quote!({
        let charge=evaluation_cost(code.len() as u64,1);
        self.memory.charge(charge)?;
        self.memory.usage.filter_ops+=charge;
    }));
    Sites::new(&evaluate).sequence(parse_quote!({
        if matches!(op, Op::And) {a.and(b)} else {a.negate().and(b.negate()).negate()}
    }));
    let expand=body(core,"Execution::expand");
    Sites::new(&expand).sequence(parse_quote!({
        let matched=ok && match step.filter_group{
            Some(group)=>this.passes(group,env)?,
            None=>true,
        };
        let before=this.count;
        let done=matched && this.join(r,level+1,pivot,env)?;
        if level==0 && this.plan.grouped {this.finish_block(before,env)?;}
        undo(trail,env);
    }));

    let sample_items = syn::parse_file(&std::fs::read_to_string(sample).unwrap()).unwrap();
    let strata: syn::Item = parse_quote!(const STRATA: u64 = 32;);
    assert_eq!(sample_items.items.iter().filter(|item| **item == strata).count(), 1);
    emit("stratum (width i : Nat) : Nat",tail(&body(sample,"position")),
        &[(parse_quote!(width),"width"),(parse_quote!(i),"i")]);
    emit("ceilSample (sum : Nat) : Nat",tail(&body(sample,"rounded")),
        &[(parse_quote!(sum),"sum")]);
    emit("useSample (prior observed : Nat) : Bool",tail(&body(sample,"raise")),
        &[(parse_quote!(uniform),"prior"),(parse_quote!(observed),"observed")]);
    emit("scaleSample (incoming total : Nat) : Nat",tail(&body(sample,"scaled")),
        &[(parse_quote!(incoming),"incoming"),(parse_quote!(total),"total")]);
    emit("singletonWitness (physical : Nat) : Bool",tail(&body(sample,"singleton")),
        &[(parse_quote!(physical),"physical")]);
    emit("correlatedPrefix (width : Nat) : Bool",tail(&body(sample,"allows_correlated_prefix")),
        &[(parse_quote!(width),"width")]);
    emit("exactPrefix (correlated : Bool) (width : Nat) : Bool",tail(&body(sample,"exact_prefix")),
        &[(parse_quote!(correlated),"correlated"),(parse_quote!(width),"width")]);
    let overlap_fields = [(parse_quote!(left),"left"),(parse_quote!(right),"right")];
    emit("overlapBudget (left right : Nat) : Bool",tail(&body(sample,"overlap_budget")),&overlap_fields);
    emit("transposedOverlapBudget (left right : Nat) : Bool",
        tail(&body(sample,"transposed_overlap_budget")),&overlap_fields);
    emit("optionalTerminalRows (matched missed : Nat) : Nat",
        tail(&body(sample,"optional_terminal_rows")),
        &[(parse_quote!(matched),"matched"),(parse_quote!(missing),"missed")]);
    let observation=body(sample,"Task::observe_optional");
    let optional_sites=Sites::new(&observation);
    optional_sites.sequence(parse_quote!({
        if self.distinct || self.skip!=0 || self.limit!=u64::MAX
            || self.conditions.nodes(0)!=0 || self.conditions.nodes(1)!=0
            || widths.contains(&0) || widths.iter().sum::<u64>()>8192
        { return None; }
    }));
    optional_sites.sequence(parse_quote!({
        if span>8192 { return None; }
        let index=|key: u32| key.wrapping_sub(first_key) as usize;
        let absent=u16::MAX;
        let mut degrees=vec![(absent,0u16);span as usize];
    }));
    optional_sites.sequence(parse_quote!({
        last_rows += middle_degree * last_degree;
        last_max = last_max.max(last_degree);
        missing += u64::from(last_degree == 0) * middle_degree;
        last_visits += u64::from(last_buckets[bucket(key, last_width)]) * middle_degree;
    }));
    optional_sites.sequence(parse_quote!({
        Some(OptionalObservation {
            atoms,
            mandatory: exact_observation(root_width as u64, middle_rows, middle_max, middle_visits),
            right: exact_observation(middle_rows, last_rows, last_max, last_visits),
            retained: optional_terminal_rows(last_rows, missing),
        })
    }));
    let advances=body(sample,"overlap_advance");
    let Expr::Tuple(pair)=tail(&advances) else {panic!("review overlap advances");};
    assert_eq!(pair.elems.len(),2);
    emit("overlapLeft (left right : Nat) : Bool",&pair.elems[0],&overlap_fields);
    emit("overlapRight (left right : Nat) : Bool",&pair.elems[1],&overlap_fields);
    emit("countBucketEntry (count : Nat) : Nat",tail(&body(sample,"count_bucket_entry")),
        &[(parse_quote!(count),"count")]);
    emit("hashProbeWork (parents visits : Nat) : Nat",tail(&body(plan,"hash_probe_work")),
        &[(parse_quote!(parents),"parents"),(parse_quote!(visits),"visits")]);
    fixed(sample,"Task::subject_overlap",r"{
        if self.is_rules() || !self.optional_starts.is_empty() || self.skip!=0
            || self.limit!=u64::MAX
            || !matches!((left[1],right[1]),(Cell::Var(a),Cell::Var(b)) if a==b)
            || !matches!(atom_pattern(left, &self.conditions.seed),
                         [Some(DEFAULT_GRAPH),None,Some(_),Some(_)])
        { return None; }
        let [Some(DEFAULT_GRAPH),None,Some(p),Some(o)] =
            atom_pattern(right,&self.conditions.seed) else { return None; };
        let other=self.pack.matching(None,Some(p),Some(o),None,View::Closure);
        let other_size=other.size_hint().1? as u64;
        let hash=other_size==width && width>0;
        let transpose=hash && size<other_size && transposed_overlap_budget(size,other_size);
        if !transpose && !overlap_budget(size,other_size) { return None; }
        let subject=|(id,[graph,subject,_,_]): (usize,Quad)| {
            (graph==DEFAULT_GRAPH && self.visible(id)).then_some(subject)
        };
        let left=(0..size).map(|i| rows.physical_at(i as usize).and_then(subject));
        let right=(0..other_size).map(|i| other.physical_at(i as usize).and_then(subject));
        if transpose {
            overlap_with_hash(width as usize,right.peekable(),left)
        } else if hash {
            overlap_with_hash(width as usize,left.peekable(),right)
        } else {
            Some((merge_subjects(&mut left.peekable(),right.peekable(),|_| {})?,None,))
        }
    }");
    fixed(sample,"merge_subjects",r"{
        let mut hits=0;
        while let (Some(&a),Some(&b))=(left.peek(),right.peek()) {
            let a=a?;
            let (advance_left,advance_right)=overlap_advance(a,b?);
            if advance_left { probe(a); let _=left.next(); }
            if advance_right { let _=right.next(); }
            hits+=u64::from(advance_left && advance_right);
        }
        Some(hits)
    }");
    fixed(sample,"overlap_with_hash",r"{
        let mut counts=[0u16;4096];
        let complete=right.clone().try_for_each(|subject| {
            let count=&mut counts[bucket(subject?,width)];
            *count=count_bucket_entry(*count);
            Some(())
        });
        if complete.is_none() {
            return Some((merge_subjects(&mut left,right.peekable(),|_| {})?,None));
        }
        let mut visits=0u64;
        let mut probe=|subject| { visits+=u64::from(counts[bucket(subject,width)]); };
        let hits=merge_subjects(&mut left,right.peekable(),&mut probe)?;
        let complete=left.try_for_each(|subject| {
            probe(subject?);
            Some(())
        });
        Some((hits,complete.map(|()| visits)))
    }");
    Sites::new(&body(core,"Execution::build")).sequence(parse_quote!({
        let index=step.offset+bucket(env[slot].unwrap(),step.physical_width as usize);
        let cells=this.memory.slots();
        cells[next]=cells[index];
    }));
    Sites::new(&expand).sequence(parse_quote!({
        self.memory.charge(1)?;
        let index=step.offset+bucket(probe_key.unwrap(),step.physical_width as usize);
        let mut next=self.memory.data()[index];
        while next!=NIL {
            self.memory.charge(1)?;
            self.memory.usage.hash_visits+=1;
            let i=next as usize;
            next=self.memory.data()[i];
            if accept(self,self.quad(i))? {return Ok(true);}
        }
    }));
    fixed(sample,"Sample::rows","{
        if incoming==0 {return 0;}
        let batch=if self.probes==STRATA {
            scaled(incoming.into(),self.total_width.into())
        } else {
            (u128::from(incoming)*u128::from(self.total_width)).div_ceil(self.probes.into())
        };
        u64::try_from(batch.max(1)).unwrap_or(u64::MAX)
    }");
    let observe=body(sample,"Task::sample");
    let sampler: Block = parse_quote!({
        let mut env=self.conditions.seed;
        let offset=if exact{i}else{position(size,i)};
        self.bind_sample(left,rows.physical_at(offset as usize)?,&mut env)?;
        if let Some(index)=middle {
            let atom=&p.body[index];
            let [_,s,pred,o]=atom_pattern(atom,&env);
            let rows=self.pack.matching(s,pred,o,None,View::Closure);
            if !singleton(rows.size_hint().1?) {return None;}
            self.bind_sample(atom,rows.physical_at(0)?,&mut env)?;
        }
        let [_,s,pred,o]=atom_pattern(right,&env);
        let matched=self.pack.matching(s,pred,o,None,View::Closure).size_hint().1? as u64;
        sum+=matched;
        peak=peak.max(matched);
    });
    let loop_body: Block = parse_quote!({for i in 0..probes #sampler});
    assert_eq!(Sites::new(&observe).blocks.iter()
        .flat_map(|b| b.stmts.iter())
        .filter(|s| **s==loop_body.stmts[0]).count(),1,"review {sample} Task::sample");
    fixed(sample,"Task::bind_sample","{
        if !self.visible(id) {return None;}
        if !self.is_rules() {
            if matches!(atom[0], Cell::Fixed(DEFAULT_GRAPH)) {q[0]=DEFAULT_GRAPH;}
            else if q[0]==DEFAULT_GRAPH {return None;}
        }
        bind_atom(atom,q,env).0.then_some(())
    }");
    fixed(sample,"Task::hash_key",r"{
        atom[1..].iter().find_map(|c| match *c {
            Cell::Var(v) if bound[v] && self.conditions.seed[v].is_none() => Some(v),
            _ => None,
        })
    }");
    fixed(sample,"Task::samples_hash_key",r"{
        let atom=&p.body[next];
        let Some(key)=self.hash_key(atom,bound) else {return false;};
        let fresh=|c: &Cell| match *c {
            Cell::Var(v) if self.conditions.seed[v].is_none()=>Some(v),
            _=>None,
        };
        let left_binds=|v: usize| {
            p.body[first].iter().any(|c| matches!(c, Cell::Var(j) if v == *j))
        };
        left_binds(key) && atom[1..].iter().filter_map(fresh).all(|v| v==key || !left_binds(v))
    }");
    Sites::new(&observe).sequence(parse_quote!({
        let observed=if exact{sum.div_ceil(probes)}else{rounded(sum)};
        let fanout=if raise(uniform,observed){observed}else{uniform};
    }));
    Sites::new(&observe).sequence(parse_quote!({
        let size=rows.size_hint().1? as u64;
        if middle.is_none() && size>STRATA
            && let Some((hits,hash_visits))=self.subject_overlap(left,&rows,size,right,width)
        {
            let uniform=width.div_ceil((self.pack.term_count() as u64).max(1));
            let peak=u64::from(hits!=0);
            return Some(JoinObservation{
                sample:Sample{
                    probes:size,total_width:hits,max_width:peak,uniform,fanout:uniform.max(peak),
                },
                hash_visits,
            });
        }
        if middle.is_some() && !allows_correlated_prefix(size) {return None;}
        let exact=exact_prefix(middle.is_some(),size);
        let probes=if exact{size}else{STRATA};
    }));
    let optimizer=body(plan,"Task::cost");
    let prefix_start: Stmt = parse_quote!(let i=(0..end).find(|&i| !used[i]).unwrap(););
    let optimizer_sites = Sites::new(&optimizer);
    let prefix_condition = unique(optimizer_sites.exprs.iter().filter_map(|expr| match expr {
        Expr::If(guard) if guard.then_branch.stmts.first()==Some(&prefix_start) => Some(&*guard.cond),
        _ => None,
    }), "correlated prefix guard");
    assert_eq!(*prefix_condition, parse_quote!(
        level==2 && end==3 && group==0 && !self.is_rules() && !hashed && !ordered
        && parents>=64 && super::sample::allows_correlated_prefix(order[0].physical_width)
        && order[0].access!=Access::Scan && order[1].access!=Access::Scan
        && order[1].sample.is_some_and(|s| s.total_width==32 && s.max_width==1)
    ));
    let partial_gate = optimizer_sites.lambda(parse_quote!(correlation),"is_some_and");
    emit("partialPrefix (width probes : Nat) : Bool",partial_gate,
        &[(parse_quote!(order[0].physical_width),"width"),(parse_quote!(s.probes),"probes")]);
    optimizer_sites.sequence(parse_quote!({
        let first=samples[rule][i];
        let sample=first.filter(|_| {
            level>0 && self.same_keys(p,order[0].atom,i,&bound)
        }).map(|observation| observation.sample);
        let correlation=correlated.filter(|(prefix,_)| {
            level==2 && !ordered && *prefix==[order[0].atom,order[1].atom,i]
        }).map(|(_,sample)| sample);
        let hash_fanout=first.filter(|_| {
            hashed && correlation.is_some_and(|s| #partial_gate)
                && self.samples_hash_key(p,order[0].atom,i,&bound)
        }).map(|observation| observation.sample.fanout);
        let hash_visits=first.filter(|observation| {
            hashed && !ordered && level==1 && order[0].access!=Access::Scan
                && parents==observation.sample.probes
                && self.samples_hash_key(p,order[0].atom,i,&bound)
        }).and_then(|observation| observation.hash_visits);
        let exact=optional.filter(|o| {
            !ordered && level>0 && o.atoms.get(level)==Some(&i)
                && order.iter().zip(o.atoms).all(|(step,atom)| step.atom==atom)
        }).map(|o| if level==1 {o.mandatory} else {o.right})
          .filter(|o| o.sample.probes==parents);
        let (sample,hash_visits)=exact.map_or((sample.or(correlation),hash_visits),|o| {
            (Some(o.sample),o.hash_visits)
        });
        self.step(p,i,(widths[i],sample,hash_fanout,hash_visits),&bound,parents,hashed,)
    }));
    optimizer_sites.sequence(parse_quote!({
        parents=optional.filter(|o| {
            !ordered && order.len()==3 && order.iter().zip(o.atoms).all(|(step,atom)| step.atom==atom)
                && o.right.sample.probes==incoming
        }).map_or_else(|| super::left_extent(incoming,parents), |o| o.retained);
        maximum=super::left_extent(top,maximum);
    }));
    let kernel="crates/pack/src/v4/matching_kernel.rs";
    fixed(kernel,"Matches::physical_at","{
        if offset>=self.end-self.cursor {return None;}
        let id=self.permutation[self.cursor+offset] as usize;
        let row=self.quads[id];
        eligible(self.query,row,self.asserted,id).then_some((id,row))
    }");

    emit("leftFallback (prior current : Nat) : Bool",tail(&body(core,"left_fallback")),
        &[(parse_quote!(before),"prior"),(parse_quote!(after),"current")]);
    emit("needsFloor (incoming joined : Nat) : Bool",tail(&body(core,"needs_floor")),
        &[(parse_quote!(incoming),"incoming"),(parse_quote!(joined),"joined")]);
    emit("bitmapWords (terms : Nat) : Nat",tail(&body(reduction,"bitmap_words")),
        &[(parse_quote!(terms),"terms")]);
    emit("entryWords (columns : Nat) : Nat",tail(&body(reduction,"entry_words")),
        &[(parse_quote!(columns),"columns")]);
    emit("preferBits (bitmap linked : Nat) : Bool",tail(&body(reduction,"prefer_bits")),
        &[(parse_quote!(bitmap),"bitmap"),(parse_quote!(linked),"linked")]);
    emit("keepKey (count bound seen : Bool) : Bool",tail(&body(reduction,"keep_key")),
        &[(parse_quote!(count),"count"),(parse_quote!(bound),"bound"),(parse_quote!(seen),"seen")]);

    fixed(core,"left_extent","{
        if needs_floor(incoming,joined) {incoming} else {joined}
    }");
    let join=body(core,"Execution::join");
    Sites::new(&join).sequence(parse_quote!({
        self.memory.charge(1)?;
        self.memory.usage.optional_probes += 1;
        let before=self.memory.usage.solutions;
        if self.expand(r,level,pivot,step,env)? {return Ok(true);}
        if left_fallback(before,self.memory.usage.solutions) {
            self.memory.usage.optional_misses += 1;
            return self.join(r,end,pivot,env);
        }
        return Ok(false);
    }));
    let visit=body(core,"Execution::emit");
    Sites::new(&visit).sequence(parse_quote!({
        self.memory.usage.solutions+=1;
        if !self.passes(0,env)? {return Ok(false);}
        if self.task.distinct {
            if !self.retain_key(env)? {return Ok(false);}
        } else if self.skip == 0 && !self.task.slots.is_empty() && !self.plan.grouped {
            let mut row=[NIL;64];
            self.project(env,&mut row);
            self.memory.push(&row[..self.task.slots.len()])?;
        }
        if self.skip>0 {self.skip-=1;} else {self.count+=1;}
    }));
    let retain=body(reduction,"Execution::retain_key");
    Sites::new(&retain).sequence(parse_quote!({
        self.memory.charge(1)?;
        self.memory.usage.distinct_probes+=1;
    }));
    Sites::new(&retain).sequence(parse_quote!({
        if !keep_key(count,bound,seen) {return Ok(false);}
        if self.plan.reduction==Reduction::Runs {self.last_key=Some(key);}
    }));
    fixed(reduction, "Execution::contains_key", "{
        while next!=NIL {
            self.memory.charge(1)?;
            self.memory.usage.distinct_visits+=1;
            let start=next as usize;
            let cells=self.memory.data();
            if &cells[start+1..start+1+key.len()]==key {return Ok(true);}
            next=cells[start];
        }
        Ok(false)
    }");
    emit("frontierLimit (free : Nat) : Nat",tail(&body(core,"frontier_limit")),&[(parse_quote!(free),"free")]);
    emit("accessCost (probes rows : Nat) : Nat", tail(&body(core, "access_cost")),
        &[(parse_quote!(probes), "probes"),(parse_quote!(rows),"rows")]);
    emit("sameFixed (head body : Nat) : Bool",tail(&body(core,"shared_id")),
        &[(parse_quote!(head),"head"),(parse_quote!(body),"body")]);
    emit("emptyBodyInterval (rules : Bool) (width : Nat) : Bool",tail(&body(core,"empty_body_interval")),
        &[(parse_quote!(rules),"rules"),(parse_quote!(width),"width")]);
    fixed(core,"could_feed","{
        head.iter().zip(body).all(|(head,body)| match (head,body) {
            (Cell::Fixed(a),Cell::Fixed(b))=>shared_id(*a,*b),
            _=>true,
        })
    }");
    let prepare=body(core,"Prepared::prepare");
    Sites::new(&prepare).sequence(parse_quote!({
        let mut fixed_heads = HashMap::<u32, Vec<&[Cell; 4]>>::new();
        let mut variable_heads = Vec::new();
        if task.is_rules() {
            for rule in &task.program {
                match rule.head[2] {
                    Cell::Fixed(predicate) => { fixed_heads.entry(predicate).or_default().push(&rule.head) }
                    Cell::Var(_) => variable_heads.push(&rule.head),
                }
            }
        }
    }));
    Sites::new(&prepare).sequence(parse_quote!({ let mut previous_width = None; }));
    Sites::new(&prepare).sequence(parse_quote!({
        task.dynamic.push(
            p.body.iter().map(|atom| {
                task.is_rules()
                    && match atom[2] {
                        Cell::Fixed(predicate) => fixed_heads
                            .get(&predicate)
                            .into_iter()
                            .flatten()
                            .chain(&variable_heads)
                            .any(|head| could_feed(head, atom)),
                        Cell::Var(_) => { task.program.iter().any(|rule| could_feed(&rule.head, atom)) }
                    }
            }).collect(),
        );
        task.widths.push(
            p.body
                .iter()
                .map(|atom| {
                    let [_, s, p, o] = atom_pattern(atom, &task.conditions.seed);
                    let key = [s, p, o];
                    if let Some((previous, width)) = previous_width
                        && previous == key
                    {
                        return width;
                    }
                    let width = pack
                        .matching(s, p, o, None, View::Closure)
                        .size_hint()
                        .1
                        .expect("Pack interval") as u64;
                    previous_width = Some((key, width));
                    width
                })
                .collect(),
        );
    }));
    let head_src = read(core);
    let (sig, guard) = unique(head_src.get("probe_pack_head").into_iter().flatten(), "rule head Pack guard");
    let expected: syn::ItemFn = parse_quote!(fn probe_pack_head(terms: usize, [g,s,p,o]: Quad) -> bool {});
    assert_eq!(sig,&expected.sig,"review {core} probe_pack_head");
    assert_eq!(guard.stmts.len(),1,"review {core} probe_pack_head");
    emit("probePackHead (terms defaultGraph g s p o : Nat) : Bool", tail(guard),
        &[(parse_quote!(terms),"terms"),(parse_quote!(DEFAULT_GRAPH),"defaultGraph"),
          (parse_quote!(g),"g"),(parse_quote!(g as usize),"g"),(parse_quote!(s as usize),"s"),
          (parse_quote!(p as usize),"p"),(parse_quote!(o as usize),"o")]);
    emit("repeatCost (inputs step : Nat) : Nat", tail(&body(core, "repeat_cost")),
        &[(parse_quote!(inputs), "inputs"),(parse_quote!(step),"step")]);
    emit("hashWords (rows : Nat) : Nat",tail(&body(core,"hash_words")),&[(parse_quote!(rows),"rows")]);
    emit("room (used increment cap : Nat) : Bool",tail(&body(budget,"room")),
        &[(parse_quote!(used),"used"),(parse_quote!(increment),"increment"),(parse_quote!(cap),"cap")]);
    emit("reclaimable (primary fallback need held : Nat) : Bool",tail(&body(budget,"reclaimable")),
        &[(parse_quote!(primary),"primary"),(parse_quote!(fallback),"fallback"),
          (parse_quote!(need),"need"),(parse_quote!(held),"held")]);
    emit("raisePeak (prior current : Nat) : Bool",tail(&body(budget,"raise_peak")),
        &[(parse_quote!(prior),"prior"),(parse_quote!(current),"current")]);
    emit("useKey (index scan : Nat) : Bool",tail(&body(plan,"keyed")),
        &[(parse_quote!(index),"index"),(parse_quote!(scan),"scan")]);
    emit("preferHash (bind hash : Bool) (a b : Nat) : Bool",tail(&body(plan,"prefer_hash")),
        &[(parse_quote!(bind),"bind"),(parse_quote!(hash),"hash"),(parse_quote!(a),"a"),(parse_quote!(b),"b")]);
    emit("tryBlocks (grouped : Bool) (maximum available cap : Nat) : Bool",
        tail(&body(plan,"can_try_blocks")),
        &[(parse_quote!(grouped),"grouped"),(parse_quote!(maximum),"maximum"),
          (parse_quote!(available),"available"),(parse_quote!(work),"cap")]);
    emit("wholeWordBytes (bytes : Nat) : Nat", tail(&body(plan,"whole_word_bytes")),
        &[(parse_quote!(bytes),"bytes")]);
    emit("tryRuleBind (rules : Bool) (scratch available quote cap : Nat) : Bool",
        tail(&body(plan,"can_try_rule_bind")),
        &[(parse_quote!(rules),"rules"),(parse_quote!(scratch),"scratch"),
          (parse_quote!(whole_word_bytes(available)),"wholeWordBytes available"),
          (parse_quote!(quote),"quote"),(parse_quote!(work),"cap")]);
    fixed(core,"Task::is_rules","{ matches!(self.output, Output::Inferred) }");
    fixed(plan,"Forecast::reservation","{
        whole_word_bytes(self.plan(choice).maximum_bytes.min(limits.bytes).min(MAX_BYTES),)
    }");

    fixed(budget, "Memory::charge", "{
        if !room(self.usage.work, amount, self.limit) {return Err(Stop::Work);}
        self.usage.work += amount;
        Ok(())
    }");
    fixed(budget,"Memory::check","{
        let used=self.cells.len() as u64 * 4;
        let bytes=words as u64 * 4;
        if !room(used,bytes,self.lease.bytes){return Err(Stop::Bytes);}
        if raise_peak(self.usage.peak_bytes,used+bytes){self.usage.peak_bytes=used+bytes;}
        Ok(())
    }");
    fixed(budget,"Memory::rewind","{self.cells.clear();}");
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
        let available=self.limit-used;
        let local=Limits{bytes:limits.bytes.min(available),..limits};
        let choice=if local.bytes==limits.bytes {
            desired
        } else {
            forecast.choose(local).map_err(|_| Stop::Busy)?
        };
    }));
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
    emit("batchRead (depth lookups visits : Nat) : Nat",tail(&body(plan,"batch_read")),
        &[(parse_quote!(depth),"depth"),(parse_quote!(lookups),"lookups"),(parse_quote!(visits),"visits")]);
    let hybrid="crates/compiler/src/v4_materialize/governed/hybrid.rs";
    emit("extraWork (fresh old : Nat) : Nat",tail(&body(hybrid,"extra_work")),
        &[(parse_quote!(fresh),"fresh"),(parse_quote!(old),"old")]);
    emit("dropTable (total rows : Nat) : Nat",tail(&body(hybrid,"drop_table")),
        &[(parse_quote!(total),"total"),(parse_quote!(rows),"rows")]);
    let mix=body(hybrid,"Plan::hybrids");
    Sites::new(&mix).sequence(parse_quote!({
        let (access,work)=step.binding;
        plan.work=plan.work.saturating_add(extra_work(work,step.work));
        plan.estimated_bytes=drop_table(plan.estimated_bytes,step.physical_width);
        if !rules {
            plan.maximum_bytes=drop_table(plan.maximum_bytes,step.physical_width);
        }
        step.access=access;
        step.work=work;
        step.hash_slot=None;
        step.offset=0;
    }));
    Sites::new(&mix).sequence(parse_quote!({
        step.offset=words as usize;
        words+=hash_words(step.physical_width);
    }));
    let choose=body(plan,"Forecast::choose");
    Sites::new(&choose).sequence(parse_quote!({
        let available=limits.bytes.min(MAX_BYTES);
        let fits=|plan:&Plan|{room(0,plan.estimated_bytes,available)&&room(0,plan.work,limits.work)};
        let mut best=fits(&self.bind).then_some(Choice::Bind);
        let mut fits_bytes=self.bind.estimated_bytes<=available;
        let alternatives=self.hash.iter().map(|p|(Choice::Hash,p))
            .chain(self.ordered.iter().map(|p|(Choice::Ordered,p)))
            .chain((0u8..).zip(&self.hybrid).map(|(i,p)|(Choice::Hybrid(i),p)),);
        for (kind,other) in alternatives {
            fits_bytes|=other.estimated_bytes<=available;
            if prefer_hash(best.is_some(),fits(other),best.map_or(0,|choice| self.plan(choice).work),other.work,) {
                best=Some(kind);
            }
        }
        if let Some(choice)=best {return Ok(choice);}
        if can_try_blocks(self.bind.grouped,self.bind.maximum_bytes,available,limits.work,) {
            return Ok(Choice::Bind);
        }
        if can_try_rule_bind(
            self.bind.rule_output,self.bind.scratch_bytes,available,self.bind.work,limits.work,
        ) {
            return Ok(Choice::Bind);
        }
        if !fits_bytes { Err(Stop::AdmissionBytes) } else { Err(Stop::AdmissionWork) }
    }));
    let step=body(plan,"Task::step");
    assert_eq!(*Sites::new(&step).local("slot"), parse_quote!(self.hash_key(&atom,bound)));
    Sites::new(&step).sequence(parse_quote!({
        let hash_fan=hash_fanout.unwrap_or(fan).min(demand);
        let probes=match hash_visits {
            Some(visits) if seek=>hash_probe_work(parents,visits),
            _=>multiply(parents,1+hash_fan),
        };
        let alternative=hash_words(width).saturating_add(build)
            .saturating_add(probes);
    }));
    Sites::new(&step).sequence(parse_quote!({
        let visits=match sample{
            Some(observation)=>observation.rows(parents).min(multiply(parents,fan)),
            None=>multiply(parents,fan),
        };
        let predicted_matches=visits.min(demand);
        let seek=u64::try_from(batch_read(self.probes.into(),parents.into(),visits.into(),))
            .unwrap_or(u64::MAX);
        let scan=multiply(parents,n);
        let prefer=if parents==0 || (seek==u64::MAX && scan==u64::MAX) {
            keyed(access_cost(self.probes,fan),n)
        }else{keyed(seek,scan)};
        let use_key=index!=Access::Scan && prefer;
        let path=if use_key {index}else{Access::Scan};
        let work=if use_key {seek}else{scan};
    }));
    let walk=body(core,"Execution::visit_pack");
    Sites::new(&walk).sequence(parse_quote!({
        if empty_body_interval(self.task.is_rules(),step.physical_width) {return Ok(());}
        let atom=&self.task.program[r].body[step.atom];
    }));
    Sites::new(&walk).sequence(parse_quote!({
        self.memory.charge(1)?;
        self.memory.usage.physical_rows+=1;
        let (id,mut q)=rows.next().expect("full index prefix");
    }));
    Sites::new(&expand).sequence(parse_quote!({
        if self.front!=0 && self.task.dynamic[r][step.atom] {
            let begin=if pivot==Some(level) {self.front} else {(self.plan.scratch_bytes/4) as usize};
            for i in (begin..self.end).step_by(5) {
                self.memory.charge(1)?;
                self.memory.usage.delta_visits+=1;
                if accept(self,self.quad(i))? {return Ok(true);}
            }
        }
        Ok(false)
    }));
    let run = body(core, "Execution::run");
    Sites::new(&run).sequence(parse_quote!({
        loop {
            self.memory.usage.rounds += 1;
            for (r, steps) in self.plan.steps.iter().enumerate() {
                if self.front == 0 {
                    self.join(r, 0, None, &mut env)?;
                } else {
                    for (level, step) in steps.iter().enumerate() {
                        if self.task.dynamic[r][step.atom] {
                            self.join(r, 0, Some(level), &mut env)?;
                        }
                    }
                }
            }
            if !self.task.is_rules() || self.memory.data().len() == self.end {
                return Ok(());
            }
            self.front = self.end;
            self.end = self.memory.data().len();
        }
    }));
    let start = body(core, "Execution::start");
    let start_tail = tail(&start);
    let Expr::Struct(fields) = start_tail else { panic!("execution state") };
    for name in ["front", "end"] {
        assert_eq!(unique(fields.fields.iter().filter(|field|
            matches!(&field.member, syn::Member::Named(id) if id == name)),name).expr, parse_quote!(0));
    }
    let expand_sites = Sites::new(&expand);
    assert_eq!(*expand_sites.condition(parse_quote!({
        if step.hash_slot.is_some() {
            self.memory.charge(1)?;
            let index = step.offset + bucket(probe_key.unwrap(), step.physical_width as usize);
            let mut next = self.memory.data()[index];
            while next != NIL {
                self.memory.charge(1)?;
                self.memory.usage.hash_visits += 1;
                let i = next as usize;
                next = self.memory.data()[i];
                if accept(self, self.quad(i))? {
                    return Ok(true);
                }
            }
        } else {
            self.visit_pack(r, step, pattern, &mut accept)?;
            if self.count >= self.task.limit {
                return Ok(true);
            }
        }
    })), parse_quote!(pivot != Some(level)));
    let head_price = body(core, "head_probe_upper");
    let price = Sites::new(&head_price);
    assert_eq!(*price.local("rising"), parse_quote!(u128::from(attempts.min(capacity))));
    let Expr::MethodCall(prior) = price.local("prior") else { panic!("head price predecessor") };
    assert_eq!(*prior.receiver, parse_quote!(rising));
    assert_eq!(prior.method, "saturating_sub");
    assert_eq!(prior.args.len(), 1);
    let earlier = term(&prior.args[0], &[]);
    let total = term(tail(&head_price), &[
        (parse_quote!(rising), "rising"), (parse_quote!(prior), "prior"),
        (parse_quote!(u128::from(attempts)), "attempts"),
        (parse_quote!(u128::from(capacity)), "capacity"),
    ]);
    println!("def headProbeUpper (attempts capacity : Nat) : Nat :=
  let rising := min attempts capacity
  let prior := rising - {earlier}
  {total}");
    fixed(core,"Prepared::envelope","{
        let choice=self.forecast.choose(limits)?;
        let plan=self.forecast.plan(choice);
        let reservation=self.forecast.reservation(choice,limits);
        let mut max_rounds=if self.task.is_rules() {
            frontier_limit(reservation-plan.scratch_bytes)
        } else {1};
        let mut work_upper=self.task.work_upper(plan,max_rounds-1);
        if self.can_retry(choice,reservation,0,limits.work) {
            let bind=&self.forecast.bind;
            let extra=if self.task.is_rules() {
                frontier_limit(reservation-bind.scratch_bytes)
            } else {1};
            max_rounds+=extra;
            work_upper=work_upper.and_then(|first| first.checked_add(self.task.work_upper(bind,extra-1)?));
        }
        Ok(Envelope{choice,reservation,max_rounds,work_upper,})
    }");
    let bound = body(core, "Task::work_upper");
    assert_eq!(bound, parse_quote!({
        if self.limit == 0 { return Some(0); }
        let mut total = plan.scratch_bytes / 4;
        let mut head_attempts = 0;
        for (r, steps) in plan.steps.iter().enumerate() {
            let prior = head_attempts;
            for step in steps.iter().filter(|step| step.hash_slot.is_some()) {
                total = total.checked_add(self.scan_upper(step))?;
            }
            total = total.checked_add(self.pass_upper(
                r, steps, plan.reduction, inferred, None, &mut head_attempts,
            )?)?;
            if inferred > 0 {
                for (level, step) in steps.iter().enumerate() {
                    if self.dynamic[r][step.atom] {
                        total = total.checked_add(self.pass_upper(
                            r, steps, plan.reduction, inferred, Some(level), &mut head_attempts,
                        )?)?;
                    }
                }
            }
            let attempts = head_attempts - prior;
            if attempts != 0 {
                let price = self.head_pack_cost(self.program[r].head);
                total = total.checked_add(attempts.checked_mul(price)?)?;
            }
        }
        let work = if plan.heads == 1 {
            single_bucket_probe_upper(head_attempts, inferred)
        } else {
            self.bitmap_work_upper(head_attempts, inferred, plan.heads)
        };
        let existing = u64::try_from(work).ok()?;
        total.checked_add(existing)
    }), "review {core} Task::work_upper");
    let pass = body(core, "Task::pass_upper");
    let prices = Sites::new(&pass);
    assert_eq!(*prices.condition(parse_quote!({
        parents = u64::try_from(repeat_cost(inferred.into(), parents.into())).ok()?;
        work = work.checked_add(parents)?;
        continue;
    })), parse_quote!(pivot == Some(level)));
    let rounds = prices.local("rounds");
    let Expr::If(repeats) = rounds else { panic!("prefix repeats") };
    let before_pivot = prices.lambda(parse_quote!(pivot), "is_some_and");
    assert_eq!(*repeats.cond, parse_quote!(pivot.is_some_and(|p| #before_pivot)));
    assert_eq!(*tail(&repeats.then_branch), parse_quote!(inferred));
    assert!(matches!(&repeats.else_branch, Some((_, last))
        if **last == parse_quote!({ 1 })));
    emit("repeatPrefix (level pivot : Nat) : Bool",
        before_pivot,
        &[(parse_quote!(level),"level"), (parse_quote!(p),"pivot")]);
    prices.sequence(parse_quote!({
        let visits = parents.checked_mul(probe + delta)?.checked_mul(rounds)?;
        work = work.checked_add(visits)?;
        parents = parents.checked_mul(step.physical_width + delta)?;
    }));
    emit("pivotSlotMatches (slot other : Nat) : Bool",tail(&body(core,"pivot_slot_matches")),
        &[(parse_quote!(slot),"slot"),(parse_quote!(other),"other")]);
    fixed(core,"shares_single_pivot_key","{
        let mut variables=first.iter().filter_map(|cell| match *cell {
            Cell::Fixed(_)=>None,
            Cell::Var(slot)=>Some(slot),
        });
        let Some(slot)=variables.next() else {return false;};
        variables.all(|other| pivot_slot_matches(slot,other)) &&
            next[1..].iter().any(|cell| matches!(cell, Cell::Var(other) if pivot_slot_matches(slot, *other)))
    }");
    println!("def usePivotKey (variables keys : List Nat) : Bool := match variables with
  | [] => false
  | slot :: rest => rest.all (pivotSlotMatches slot) && keys.any (pivotSlotMatches slot)");

    let minimum=body(core,"head_minimum");
    let Expr::Match(temp)=tail(&minimum) else {panic!("static head substitution")};
    assert_eq!(*temp.expr,parse_quote!(cell));
    let [fixed_arm, variable]: &[_;2]=temp.arms.as_slice().try_into().unwrap();
    assert_eq!(*fixed_arm, parse_quote!(Cell::Fixed(id) => id,));
    assert_eq!(variable.pat,parse_quote!(Cell::Var(_)));
    assert!(variable.guard.is_none());
    let unknown=term(&variable.body,&[]);
    println!("def headMinimum (fixed : Option Nat) : Nat := fixed.getD {unknown}");

    let head = body(core, "Task::head_pack_cost");
    let sites = Sites::new(&head);
    let matching = unique(sites.exprs.iter().filter_map(|e| match e {
        Expr::MethodCall(m) if m.method == "matching" => Some(m),
        _ => None,
    }), "head Pack interval");
    assert_eq!(matching.args.len(), 5);
    let sub = &matching.args[0];
    let pred = &matching.args[1];
    let obj = &matching.args[2];
    let graph = &matching.args[3];
    assert_eq!(matching.args[4], parse_quote!(View::Closure));
    assert_eq!(head, parse_quote!({
        if !probe_pack_head(self.pack.term_count(), head.map(head_minimum)) {
            return 0;
        }
        let [_g, s, p, o] = head.map(|cell| match cell {
            Cell::Fixed(id) => Some(id),
            Cell::Var(_) => None,
        });
        let width = self.pack.matching(#sub, #pred, #obj, #graph, View::Closure)
            .size_hint().1.expect("Pack interval") as u64;
        access_cost(self.probes, width)
    }), "review {core} Task::head_pack_cost");
    let inputs = [(parse_quote!(_g),"graph"),(parse_quote!(s),"subject"),
        (parse_quote!(p),"predicate"),(parse_quote!(o),"object"),
        (parse_quote!(None),"none")];
    println!("def ruleHeadLookup {{α : Type}} (graph subject predicate object : Option α) :
  Option α × Option α × Option α × Option α := ({}, {}, {}, {})",
        term(graph, &inputs), term(sub, &inputs), term(pred, &inputs), term(obj, &inputs));
    fixed("crates/pack/src/v4/matching_kernel.rs","Matches::size_hint",
        "{ (0, Some(self.end - self.cursor)) }");

    let partition_price: Block=parse_quote!({
        let visits = u64::try_from(plan::batch_read(
            self.probes.into(), parents.into(), step.physical_width.into(),
        )).ok()?;
        work = work.checked_add(visits)?;
        parents = step.physical_width;
    });
    let partition_guard=unique(prices.exprs.iter().filter_map(|expr| match expr {
        Expr::If(branch) if branch.then_branch==partition_price && branch.else_branch.is_some() => Some(&*branch.cond),
        _=>None,
    }),"partitioned pivot price");
    assert_eq!(*partition_guard,parse_quote!(pivot==Some(0) && level==1 && step.access!=Access::Scan &&
        step.hash_slot.is_none() && delta==0 && shares_single_pivot_key(
            &self.program[r].body[steps[0].atom], &self.program[r].body[step.atom],
        )));
    let Expr::If(terminal) = prices.local("terminal") else { panic!("terminal price") };
    assert_eq!(*terminal.cond, parse_quote!(self.is_rules()));
    assert_eq!(terminal.then_branch, parse_quote!({
        *head_attempts = head_attempts.checked_add(parents)?;
        (self.program[r].filters.len() as u64).checked_add(2)?
    }));
    Sites::new(&walk).sequence(parse_quote!({
        let [_, s, p, o] = pattern;
        let pack = self.task.pack;
        let mut rows = if step.access == Access::Scan {
            pack.matching(None, None, None, None, View::Closure)
        } else {
            self.memory.charge(access_cost(self.task.probes, 0))?;
            self.memory.usage.intervals += 1;
            pack.matching(s, p, o, None, View::Closure)
        };
    }));
    let pack = "crates/pack/src/v4.rs";
    fixed(pack,"PackV4::term_count","{self.terms.len()}");
    let validate = body(pack,"PackV4::validate_with_terms");
    let checked_ids: Block = parse_quote!({
        let [g,s,p,o]=*quad;
        for id in [s,p,o].into_iter().chain((g!=DEFAULT_GRAPH).then_some(g)) {
            ensure!((id as usize)<terms.len(),"invalid Pack v4 quad term ID");
        }
    });
    assert_eq!(Sites::new(&validate).blocks.iter()
        .flat_map(|b| b.stmts.windows(checked_ids.stmts.len()))
        .filter(|w| *w==checked_ids.stmts).count(),
        1,"review {pack} PackV4::validate_with_terms");
    let derive = body(core,"Execution::derive");
    let sites = Sites::new(&derive);
    let probe = sites.lambda(parse_quote!(self.max_head), "is_some_and");
    let key_compare = term(probe,&[(parse_quote!(self.quad(i)),"top"),(parse_quote!(q),"key")]);
    println!("def probeHeadBucket (present : Bool) (top key : Nat) : Bool := present && {key_compare}");
    let suffix: Expr = parse_quote!(self.count as usize - prefix);
    let bits: Expr = parse_quote!(u32::BITS as usize);
    let savings = unique(sites.exprs.iter().copied().filter(|e|
        matches!(e, Expr::Binary(b) if *b.left == suffix && *b.right == bits)),
        "head prefix savings test");
    emit("headPrefixSavings (suffix : Nat) : Bool", savings,
        &[(suffix,"suffix"),(bits,"32")]);
    assert_eq!(derive,parse_quote!({
        let p=&self.task.program[r];
        for &(filter,slot) in &p.filters {
            self.memory.charge(1)?;
            let term=env[slot].ok_or(Stop::InvalidHead)?;
            if !filters::holds(filter,self.task.kind(term)) {return Ok(());}
        }
        let [Some(g),Some(s),Some(pred),Some(o)]=atom_pattern(&p.head,env) else {
            return Err(Stop::InvalidHead);
        };
        let resource=|id| matches!(self.task.kind(id), b'I' | b'B');
        if !resource(s) || self.task.kind(pred)!=b'I' || o==DEFAULT_GRAPH
            || (g!=DEFAULT_GRAPH && !resource(g))
        {
            return Err(Stop::InvalidHead);
        }
        let q=[g,s,pred,o];
        if probe_pack_head(self.task.pack.term_count(),q) {
            self.memory.charge(access_cost(self.task.probes,0))?;
            self.memory.usage.intervals+=1;
            let mut rows=self.task.pack.matching(Some(s),Some(pred),Some(o),None,View::Closure);
            for _ in 0..rows.size_hint().1.unwrap() {
                self.memory.charge(1)?;
                self.memory.usage.physical_rows+=1;
                let (id,existing)=rows.next().unwrap();
                if existing==q && self.task.visible(id) {return Ok(());}
            }
        }
        self.memory.charge(1)?;
        let probe = !self.head_bitmap && self.max_head.is_some_and(|i| #probe);
        let words = self.task.head_bitmap_words;
        let heads = self.plan.heads;
        if probe && heads > 1 && words > heads
            && self.count as usize >= head_bitmap_cutoff(words, heads)
        {
            let charge = head_bitmap_charge(words as u64, self.count);
            if self.memory.can_charge(charge) {
                self.install_head_bitmap(charge)?;
            }
        }
        if self.head_bitmap {
            let object = o as usize;
            let base = (self.plan.scratch_bytes / 4) as usize;
            let slot = head_bitmap_slot(heads, base, object / 32);
            let bit = head_bitmap_mask(object);
            if self.memory.data()[slot] & bit != 0 {
                self.memory.push(&[NIL, g, s, pred, o])?;
                self.memory.slots()[slot] &= !bit;
                self.count += 1;
            }
            return Ok(());
        }
        let index=bucket(hash(q),self.plan.heads);
        let first=self.memory.data()[index];
        let mut runs=self.head_runs;
        if probe && self.plan.heads == 1 && self.count as usize >= HEAD_INDEX_AT {
            let (found, new) = self.probe_single_bucket(q)?;
            if found {
                return Ok(());
            }
            runs = new;
        } else if probe {
            let mut next=first;
            if self.plan.heads==1 && !matches!(runs, HeadRuns::Unordered) && next!=NIL {
                self.memory.charge(1)?;
                let i=next as usize;
                let last=self.quad(i);
                if last==q {return Ok(());}
                next=self.memory.data()[i];
                if last>q {
                    runs=match runs {
                        HeadRuns::One=>HeadRuns::Two(self.count as usize),
                        _=>HeadRuns::Unordered,
                    };
                } else if let HeadRuns::Two(prefix)=runs && #savings {
                    if self.contains_head_range(0,prefix,q,false)? {return Ok(());}
                    next=NIL;
                }
            }
            while next!=NIL {
                self.memory.charge(1)?;
                let i=next as usize;
                if self.quad(i)==q {return Ok(());}
                next=self.memory.data()[i];
            }
        }
        let pos=self.memory.data().len();
        self.memory.push(&[first,g,s,pred,o])?;
        self.memory.slots()[index]=pos as u32;
        self.head_runs=runs;
        if !probe {self.max_head=Some(pos);}
        self.count+=1;
        Ok(())
    }),"review {core} Execution::derive");
    fixed(core,"Execution::quad","{ self.memory.data()[i+1..i+5].try_into().unwrap() }");
    let prefix = body(core,"Execution::contains_head_range");
    let sites = Sites::new(&prefix);
    let hit = sites.condition(parse_quote!({ return Ok(true); }));
    let right = unique(sites.exprs.iter().filter_map(|e| match e {
        Expr::If(b) if b.then_branch == parse_quote!({ low=mid+1; }) => Some(&*b.cond),
        _ => None,
    }),"head prefix search direction");
    let keys = [(parse_quote!(key),"key"),(parse_quote!(q),"target")];
    emit("headPrefixHit (key target : Nat) : Bool", hit, &keys);
    emit("headPrefixRight (key target : Nat) : Bool", right, &keys);
    assert_eq!(prefix,parse_quote!({
        let base=(self.plan.scratch_bytes/4) as usize;
        while low<high {
            let mid=low+(high-low)/2;
            self.memory.charge(1)?;
            let row = base + 5 * mid;
            let pos = if indexed {
                self.memory.data()[row] as usize
            } else {
                row
            };
            let key = self.quad(pos);
            if #hit {return Ok(true);}
            if #right {low=mid+1;} else {high=mid;}
        }
        Ok(false)
    }),"review {core} Execution::contains_head_range");
    println!("def headPrefixSearch (keys : Nat → Nat) (target : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, _ => (false, 0)
  | fuel+1, low, high =>
    if low < high then
      let mid := low + (high-low)/2
      let key := keys mid
      if headPrefixHit key target then (true, 1)
      else
        let result := if headPrefixRight key target then
          headPrefixSearch keys target fuel (mid+1) high
          else headPrefixSearch keys target fuel low mid
        (result.1, result.2+1)
    else (false, 0)");
    fixed(core,"Prepared::can_retry","{
        let plan = self.forecast.plan(choice);
        let bind = &self.forecast.bind;
        matches!(choice, Choice::Hash | Choice::Hybrid(_))
            && (self.task.row_words() > 0 || plan.reduction == Reduction::Table)
            && budget::reclaimable(
                plan.scratch_bytes,
                bind.scratch_bytes,
                bind.estimated_bytes,
                held,
            )
            && budget::room(used, bind.work, cap)
    }");
    fixed(core,"Execution::start","{
        Self {
            task,
            plan,
            memory,
            count: 0,
            last_key: None,
            max_head: None,
            head_runs: HeadRuns::One,
            sorted_head_blocks: 0,
            head_bitmap: plan.heads > 1 && task.head_bitmap_words != 0 && task.head_bitmap_words <= plan.heads,
            skip: task.skip,
            front: 0,
            end: 0,
        }
    }");
    fixed(core,"Prepared::execute","{
        let (mut choice, memory) =
            pool.admit(&self.forecast, limits)
                .map_err(|reason| Rejected {
                    reason,
                    plan: None,
                    retried_from: None,
                    usage: Usage::default(),
                })?;
        let mut state = Execution::start(&self.task, self.forecast.plan(choice), memory);
        let mut retried_from = None;
        let mut outcome = state.run();
        if outcome == Err(Stop::Bytes)
            && self.can_retry(
                choice,
                state.memory.usage.reserved_bytes,
                state.memory.usage.work,
                limits.work,
            )
        {
            retried_from = Some(choice);
            choice = Choice::Bind;
            state.memory.rewind();
            state = Execution::start(&self.task, &self.forecast.bind, state.memory);
            outcome = state.run();
        }
        if let Err(reason) = outcome {
            return Err(Rejected {
                reason,
                plan: Some(choice),
                retried_from,
                usage: state.memory.usage,
            });
        }
        let plan = state.plan;
        Ok(Answer {
            task: self,
            choice,
            retried_from,
            count: state.count,
            start: if self.task.row_words() == 0 {
                state.memory.data().len()
            } else {
                (plan.scratch_bytes / 4) as usize
                    + if plan.reduction == Reduction::Table {
                        (self.task.skip - state.skip) as usize * (1 + self.task.slots.len())
                    } else {
                        0
                    }
            },
            linked: self.task.is_rules() || plan.reduction == Reduction::Table,
            width: if plan.reduction == Reduction::Table {
                1 + self.task.slots.len()
            } else {
                self.task.row_words()
            },
            memory: state.memory,
        })
    }");

    let blocks="crates/compiler/src/v4_materialize/governed/blocks.rs";
    emit("blockBytes (columns roots : Nat) : Nat",tail(&body(blocks,"block_bytes")),
        &[(parse_quote!(columns),"columns"),(parse_quote!(roots),"roots")]);
    emit("preferBlocks (stable : Bool) (bytes flat : Nat) : Bool",tail(&body(blocks,"prefer_blocks")),
        &[(parse_quote!(stable),"stable"),(parse_quote!(bytes),"bytes"),(parse_quote!(flat),"flat")]);
    emit("copies (prior current : Nat) : Nat",tail(&body(blocks,"copies")),
        &[(parse_quote!(before),"prior"),(parse_quote!(after),"current")]);
    for (rust,lean) in [("low","blockLow"),("high","blockHigh")] {
        emit(&format!("{lean} (n : Nat) : Nat"),tail(&body(blocks,rust)),&[(parse_quote!(n),"n")]);
    }
    emit("repeats (lo hi : Nat) : Nat",tail(&body(blocks,"repeats")),
        &[(parse_quote!(lo),"lo"),(parse_quote!(hi),"hi")]);
    let price=body(plan,"Task::cost");
    Sites::new(&price).sequence(parse_quote!({
        let flat=self.payload(reduction,output);
        let blocks=self.block_payload(&steps[0][0],flat);
        let estimated_bytes=scratch_bytes.saturating_add(blocks.unwrap_or(flat));
        let maximum_bytes=if self.is_rules(){MAX_BYTES}else{
            scratch_bytes.saturating_add(blocks.unwrap_or_else(||self.payload(reduction,upper)))
        };
        Plan{
            steps,
            reduction,
            grouped:blocks.is_some(),
            work:if self.limit==0 {0}else{total},
            scratch_bytes,
            estimated_bytes,
            estimated_rows,
            maximum_bytes,
            heads,
            rule_output:self.is_rules(),
        }
    }));
    fixed(blocks,"Task::block_payload","{
        if self.distinct || !matches!(self.output, Output::Select(_)) {
            return None;
        }
        let root = &self.program[0].body[first.atom];
        // A missing slot is always unbound. A later OPTIONAL variable
        // has a slot and must not be treated as missing.
        let stable = self.slots.iter().flatten().all(|slot| {
            root.iter()
                .any(|cell| matches!(cell, Cell::Var(v) if v == slot))
        });
        let bytes = block_bytes(
            self.slots.len() as u64,
            first.physical_width.min(self.limit),
        );
        prefer_blocks(stable, bytes, flat).then_some(bytes)
    }");
    fixed(blocks,"Execution::finish_block","{
        let n = copies(before, self.count);
        if n == 0 {
            return Ok(());
        }
        let mut row = [NIL; 66];
        row[0] = low(n) as u32;
        row[1] = high(n) as u32;
        self.project(env, &mut row[2..]);
        self.memory.push(&row[..2 + self.task.slots.len()])
    }");
    fixed(blocks,"decode","{
        let count = repeats(u64::from(block[0]), u64::from(block[1]));
        (&block[2..], count)
    }");
    fixed(core,"Answer::grouped_rows","{
        let grouped = self.task.forecast.plan(self.choice).grouped;
        grouped.then(|| {
            self.memory.data()[self.start..]
                .chunks_exact(self.width + 2)
                .map(blocks::decode)
        })
    }");
    fixed(core,"Answer::rows","{
        let data = &self.memory.data()[self.start..];
        let grouped = self.task.forecast.plan(self.choice).grouped;
        let skip = usize::from(self.linked);
        let width = if grouped {
            self.width + 2
        } else {
            self.width.max(1)
        };
        let mut blocks = data.chunks_exact(width);
        let mut remaining = 0u64;
        let mut row = &data[..0];
        std::iter::from_fn(move || {
            if !grouped {
                return blocks.next().map(|r| &r[skip..]);
            }
            if remaining == 0 {
                (row, remaining) = blocks::decode(blocks.next()?);
            }
            remaining -= 1;
            Some(row)
        })
    }");
    let sdk = "src/engine/governed.rs";
    let write_answer = body(sdk,"write_answer");
    let decode: Block = parse_quote!({
        fields.clear();
        for (var, &id) in vars.iter().zip(row) {
            if id != u32::MAX {
                fields.push((var, term(id)?.parse::<Term>()?));
            }
        }
        Ok(())
    });
    let traversal: Block = parse_quote!({
        let decode = |fields: &mut Vec<_>, row: &[u32]| -> Result<()> #decode;
        if let Some(runs) = answer.grouped_rows() {
            for (row, count) in runs {
                decode(&mut fields, row)?;
                for _ in 0..count {
                    writer.serialize(fields.iter().map(|(v, t)| (*v, t)))?;
                }
            }
        } else {
            for row in answer.rows() {
                decode(&mut fields, row)?;
                writer.serialize(fields.iter().map(|(v, t)| (*v, t)))?;
            }
        }
        writer.finish()?;
    });
    let sites = Sites::new(&write_answer);
    assert_eq!(sites.blocks.iter().flat_map(|block| block.stmts
        .windows(traversal.stmts.len())).filter(|actual| *actual==traversal.stmts).count(),
        1, "review {sdk} grouped writer");
}
