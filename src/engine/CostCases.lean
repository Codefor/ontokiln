import src.engine.Cost

namespace Cost.Cases

theorem bounds : work true 0 0 = 0 ∧ work true 1 1 = 3 ∧
    work true 8 0 = 8 ∧ work true 9 0 = 10 ∧ work false 9 9 = 9 ∧
    work true 10000000 100 = 150 ∧ work true 100000000 100 = 156 := by decide

theorem output_edges : outputFits 0 0 ∧ outputFits 17 17 ∧ !outputFits 17 16 := by decide

theorem save_edges :
    savePublication false true true true = (false, false) ∧
    savePublication true false true true = (false, false) ∧
    savePublication true true false true = (false, false) ∧
    savePublication true true true false = (true, false) ∧
    savePublication true true true true = (true, true) := by decide

theorem layout : body 0 0 0 0 0 = 56 ∧ body 1 9 3 7 11 = 420 ∧
    body 0 8 0 0 0 = 345 := by decide

theorem pages : slots 0 = 0 ∧ slots 1 = 512 ∧ slots 512 = 512 ∧
    slots 513 = 1024 ∧ sortBytes 513 24 8 = 40960 := by decide

theorem exact : run 0 [.retain] = some ⟨0,0,true⟩ ∧
    run 2 [.retain, .retain] = some ⟨2,2,false⟩ ∧
    run 2 [.retain, .retain, .release 1, .retain] = some ⟨2,2,false⟩ := by decide

theorem drain : run 1 [.retain, .retain, .release 1, .retain] = some ⟨0,1,true⟩ ∧
    run 3 [.retain, .retain, .stop, .release 2, .retain] = some ⟨0,2,true⟩ ∧
    run 2 [.retain, .release 2] = none := by decide

theorem stream_edges :
    sliceSize 0 = 0 ∧ sliceSize 65535 = 65535 ∧ sliceSize 65536 = 65536 ∧
    sliceSize 65537 = 65536 ∧ saveScratch 2 5 11 = 65576 ∧
    loadScratch 2 9 5 11 = 65578 := by decide

theorem stream_changed :
    admitStream true true true ∧ ¬admitStream true false true ∧
    ¬admitStream false true true ∧ ¬admitStream true true false := by decide

theorem column_stop :
    columnVisits false [] = 0 ∧ columnVisits false [false, false] = 2 ∧
    columnVisits false [false, true, false, false] = 2 ∧
    columnVisits true [false, true] = 0 := by decide

theorem head_prefix_budget :
    !headSearchPays 32 ∧ headSearchPays 33 ∧ headSearchPays 64 := by decide

theorem seed_edges :
    seedRows 0 0 = 0 ∧ seedRows 4 2 = 2 ∧ seedRows 5 3 = 0 ∧
    seedRows 100000000 900000 = 900000 := by decide

theorem compact_edges :
    orderSlots 0 0 = 0 ∧ orderSlots 9 5 = 9 ∧ orderSlots 9 4 = 4 ∧
    orderSlots 9 3 = 4 ∧ orderSlots 9 2 = 2 ∧ orderSlots 9 0 = 2 ∧
    compactLimit 9 11 10 = 473 ∧ indexedBytes 9 11 = 378 := by decide

theorem digest_edges :
    sameInput true false true ∧ ¬sameInput true true false ∧
    sameInput false true false ∧ ¬sameInput false false true ∧
    hashWork true 70000 = 210104 ∧ hashWork false 70000 = 210052 := by decide

theorem pivots :
    tryPivot none ∧ ¬tryPivot (some 0) ∧ tryPivot (some 1) ∧
    roundVisits [(some 0, [100,0]), (none, [2,3]), (some 1, [1,0])] = 9 := by decide

theorem fanout :
    visits [] = 0 ∧ leaves [] = 1 ∧ visits [7,0,100] = 7 ∧
    leaves [7,0,100] = 0 ∧ visits [3,2,4] = 33 ∧ leaves [3,2,4] = 24 := by decide

theorem frontier :
    newFacts [1,3] [2,3,5] = [2,5] ∧ newFacts [1,2] [2] = [] ∧
    roundsLimit false 0 = 0 ∧ roundsLimit true 0 = 1 ∧
    roundsLimit true 9 = 10 := by decide

theorem key_priority :
    demand ⟨true, true, true⟩ = some .subjectPredicate ∧
    demand ⟨false, true, true⟩ = some .predicateObject ∧
    demand ⟨true, false, true⟩ = some .subject ∧
    demand ⟨false, false, true⟩ = none := by decide

theorem index_cost :
    let chain := [BoundKeys.mk false true false, ⟨false,true,false⟩, ⟨true,true,false⟩]
    postings chain = 2 ∧ postings [] = 1 ∧
    postings (chain ++ [⟨true,false,false⟩, ⟨false,true,true⟩]) = 4 ∧
    indexWrites chain 9 45 = 198 ∧ indexPayload chain 8 54 1 = 880 := by decide

theorem cursor_limit :
    ¬useBuckets 0 0 ∧ ¬useBuckets 31 4 ∧ useBuckets 32 4 ∧
    cursorBytes 31 4 = 0 ∧ cursorBytes 32 4 = 16 ∧
    bucketWork 31 4 = 0 ∧ bucketWork 32 4 = 144 ∧
    cursorBytes 104500000 1000003 = 4000012 ∧
    bucketWork 104500000 1000003 = 422000012 := by decide

theorem ties :
    destination [2,0,2,1,2] [] 2 = 2 ∧ destination [2,0,2,1,2] [2,0] 2 = 3 ∧
    destination [2,0,2,1,2] [2,0,2] 1 = 1 ∧
    distribute (fun n : Nat => n % 3) 3 [5,0,2,1,8] = [0,1,5,2,8] := by decide

theorem iri_edges :
    ¬shortIri 0 ∧ shortIri 1 ∧ shortIri 128 ∧ ¬shortIri 129 ∧
    recentBytes 0 = 0 ∧ recentBytes 4 = 1064 := by decide

theorem source_runs :
    laneCalls id none [] = 0 ∧ laneCalls id none [7,7,0,7,129,7] = 3 ∧
    laneCalls id none [1,2,1] = 3 ∧ laneCalls id none [128,128] = 1 ∧
    sourceCalls id [1,1,1] [2,2,2] 0 = 5 ∧
    sourceCalls id [1,1,2] [1,1,1] 2 = 8 := by decide

theorem sort_limits :
    comparisons 0 false = 0 ∧ comparisons 1 false = 0 ∧
    comparisons 7 true = 6 ∧ comparisons 8 false = 31 ∧
    comparisons 9 false = 44 ∧ comparisons 513 false = 5642 := by decide

theorem stage_edges :
    charged (some 3) 5 = 3 ∧ ¬denied (some 3) 3 ∧ denied (some 3) 4 ∧
    denied (some 0) 1 ∧ ¬denied none (2^64) ∧ charged none (2^64) = 2^64-1 ∧
    contribution (some 5) 3 4 = 2 ∧ contribution (some 5) 5 1 = 0 ∧
    contribution none (2^64-2) 3 = 1 := by decide

theorem bad_return :
    let held := guarded 1 empty .retain
    let bad := guarded 1 held (.release 2)
    ¬publishable held ∧ publishable (guarded 1 held (.release 1)) ∧
    bad.live = 1 ∧ bad.stopped ∧ ¬publishable (guarded 1 bad (.release 1)) := by decide

theorem readers :
    requestWork 8 [1,2] [1,3] = (19,8) ∧ residentBytes 2 1 8 8 [] = 85 ∧
    residentBytes 2 1 8 8 [[1,513],[],[0,512]] = 49237 := by decide

theorem hash_order :
    let bucket := [none, some 7, some 7, none, some 8]
    hashRows false 5 bucket = [8,7,7] ∧ hashRows true 5 bucket = [8,7,7] ∧
    hashRows false 5 [none] = [] ∧ hashRows true 5 [none] = [5] ∧
    hashRows true 6 [] = [6] := by decide

theorem hash_demand :
    let bucket := [some 7, none, some 8, none]
    enough bucket 0 0 ∧ ¬enough bucket 1 1 ∧ enough bucket 1 2 ∧
    ¬enough bucket 2 3 ∧ enough bucket 3 4 ∧ enough [] 1 0 := by decide

theorem forecast :
    seekBatch 8 3 2 = 30 ∧ seekBatch 9 0 10 = 0 ∧ hashPayload 3 = 72 := by decide

theorem pack_quad :
    packQuad 4 99 (99, 1, 2, 3) ∧ packQuad 4 99 (0, 1, 2, 3) ∧
    ¬packQuad 4 99 (4, 1, 2, 3) ∧ ¬packQuad 4 99 (99, 1, 4, 3) := by
  simp [packQuad]

theorem unseen_head :
    unseenHead 7 [9, 7, 2] = false ∧ unseenHead 8 [9, 7, 2] = true ∧
    unseenHead 8 [] = true := by decide

theorem singleton_sample :
    oneWitness 0 = false ∧ oneWitness 1 = true ∧ oneWitness 2 = false := by decide

theorem coordinate_feeding :
    sharedCoordinate (some 1) (some 1) ∧ sharedCoordinate none (some 2) ∧
      ¬sharedCoordinate (some 1) (some 2) := by
  simp [sharedCoordinate]

theorem ceiling :
    reserveAll 12 4 [4,4] = some 12 ∧ reserveAll 12 4 [4,5] = none ∧
    reserve 0 0 0 = some 0 ∧ reserve 0 1 0 = none ∧
    reserve (2^64-1) (2^64-1) 1 = none := by decide

theorem strategy :
    choosePlan true true 5 4 = some true ∧ choosePlan true true 4 4 = some false ∧
    choosePlan false true 1 4 = some true ∧ choosePlan true false 3 1 = some false ∧
    choosePlan false false 0 0 = none ∧ preferSeek 2 3 ∧ ¬preferSeek 3 3 := by decide

theorem frontier_space : frontierLimit 19 = 1 ∧ frontierLimit 20 = 2 ∧
    frontierLimit 180 = 10 := by decide

theorem frontier_batches :
    perPivot 3 [2, 1, 4] = 21 ∧ perPivot 3 [] = 0 ∧
    pivotRounds [2, 0, 1, 4] = 3 ∧ frontierWidths 1 [3, 4, 8] = [2, 1, 4] := by decide

theorem head_visit_budget :
    headVisitBudget 7 0 = 0 ∧ headVisitBudget 0 7 = 0 ∧
      headVisitBudget 5 3 = 3 ∧ headVisitBudget 2 5 = 7 := by decide

theorem head_pack_scope :
    headPackMayRead (some 3) (some 4) none (0, 3, 4, 8) ∧
      headPackMayRead (some 3) (some 4) none (4294967295, 3, 4, 8) ∧
      ¬ headPackMayRead (some 3) (some 4) none (0, 3, 8, 4) := by
  simp [headPackMayRead, fitsCoordinate]

theorem index_checkpoint :
    indexWindowEnd 0 8193 = 4096 ∧ indexWindowEnd 8192 8193 = 8193 ∧
    continueIndex true true = true ∧ continueIndex true false = false ∧
    continueIndex false true = false := by decide

theorem index_bytes :
    indexByte 258 0 = 2 ∧ indexByte 258 1 = 1 ∧
    indexByte 0x81020304 2 = 2 ∧ indexByte 0x81020304 3 = 129 := by decide

theorem index_cursor_span :
    indexSpanFits 256 1028 = true ∧ indexSpanFits 256 1027 = false := by decide

theorem primary_graph_runs :
    spoGraphRuns 64 = true ∧ spoGraphRuns 65 = false := by decide

theorem primary_histogram :
    spoHistogramFits 4096 1024 = true ∧ spoHistogramFits 4095 1024 = false ∧
    spoHistogramFits 4096 0 = false := by decide

theorem primary_take_head :
    spoTakeHead 4095 4097 = some 4096 ∧ spoTakeHead 4096 4097 = none := by decide

theorem pivot_lookup_cases :
    sharedPivotKey [3, 3] [1, 3] = true ∧
    sharedPivotKey [3, 4] [3] = false ∧ sharedPivotKey [3] [] = false ∧
    pivotRow [some 4, none, none] 3 = [4, 3, 3] ∧
    keyedVisits [1, 3] [3, 3, 1, 2] = 3 ∧
    keyedVisits [1, 1] [1, 2] = 2 ∧
    headMinimum (some 99) = 99 ∧ headMinimum none = 0 := by decide

theorem optional_bag :
    leftBag 3 [] = [3] ∧ leftBag 3 [4, 4] = [4, 4] ∧
    leftCeiling 7 0 = 7 ∧ leftCeiling 2 3 = 6 := by decide

theorem distinct_budget :
    keepDistinct false false false ∧ ¬keepDistinct true false false ∧
    keepDistinct true true false ∧ ¬keepDistinct false true true ∧
    seenWords 0 = 1 ∧ seenWords 31 = 1 ∧ seenWords 32 = 2 ∧
    linkedWords 2 = 3 ∧ useBits 7 7 ∧ ¬useBits 9 8 := by decide

theorem portfolio :
    cheaper (cheaper none none) (some 8) = some 8 ∧
    cheaper (cheaper (some 5) (some 3)) (some 10) = some 3 ∧
    cheaper (cheaper (some 9) (some 6)) (some 5) = some 5 ∧
    cheaper (cheaper none none) none = none := by decide

theorem filter_scope :
    filterAnd none (some false) = some false ∧ filterAnd none (some true) = none ∧
    filterOr none (some true) = some true ∧ filterOr none (some false) = none ∧
    ¬retainFilter none ∧ ¬retainFilter (some false) ∧ retainFilter (some true) ∧
    checkedExtension 7 [(1, none), (2, some false)] = [7] ∧
    checkedExtension 7 [(1, some true), (1, some true), (3, none)] = [1,1] ∧
    evalCost 4 3 = 12 := by decide

theorem sampled_skew :
    midpoint 128 0 = 2 ∧ midpoint 129 31 = 126 ∧
    calibrated 2 0 = 2 ∧ calibrated 1 33 = 2 ∧
    calibrated 0 0 = 0 ∧ calibrated 1 (32 * 256) = 256 := by decide

theorem sparse_probe :
    sampleOutput 0 100 = 0 ∧ sampleOutput 1024 0 = 1 ∧
    sampleOutput 128 1 = 4 ∧ sampleOutput 11 3 = 2 ∧
    sampleOutput 20 32 = 20 := by decide

theorem batch_price :
    batchRead 28 900000 89100000 = 139500000 ∧
    batchRead 8 17 0 = 272 ∧ batchRead 0 0 0 = 0 ∧
    batchRead 5 12 1 = 121 := by decide

theorem mixed_plan :
    replacedWork 100 20 42 = 122 ∧ releasedBytes 130 5 = 10 ∧
    bestOffer 120 24 [(190, 0), (90, 48), (120, 24)] = some 120 ∧
    bestOffer 119 24 [(190, 0), (90, 48), (120, 24)] = none ∧
    bestOffer 120 23 [(120, 24)] = none ∧
    bestOffer 120 48 [(120, 24), (90, 48), (110, 16)] = some 90 := by decide

theorem retry_budget :
    mayReplan 24 0 48 48 5 7 12 ∧
    ¬mayReplan 24 24 48 48 5 7 12 ∧
    ¬mayReplan 24 0 49 48 5 7 12 ∧
    ¬mayReplan 24 0 48 48 5 7 11 ∧
    reusePeak 48 32 = 48 ∧ reusePeak 12 32 = 32 ∧
    retryCharge 12 [2,3] [1,6] = some 12 ∧ retryCharge 11 [2,3] [1,6] = none := by decide

theorem projection_blocks :
    projectedBag [([4,9],2), ([6,7],0), ([4,9],1), ([3,8],1)] =
      [[4,9], [4,9], [4,9], [3,8]] ∧
    blockBytes 1 900000 = 10800000 ∧ blockBytes 64 0 = 0 ∧
    preferBlocks true 1 3 37 ∧ ¬preferBlocks true 1 3 36 ∧
    ¬preferBlocks false 1 3 37 := by decide

theorem bound_block_attempt :
    mayTryBlocks true 48 48 5 ∧ ¬mayTryBlocks false 48 48 5 ∧
    ¬mayTryBlocks true 48 47 5 ∧ ¬mayTryBlocks true 48 48 0 := by decide

theorem rule_byte_attempt :
    mayTryRuleBind true 24 24 318 318 ∧
    ¬mayTryRuleBind true 24 23 318 318 ∧
    ¬mayTryRuleBind false 24 24 318 318 ∧
    ¬mayTryRuleBind true 24 24 318 317 ∧
    ¬mayTryRuleBind true 24 24 0 0 := by decide

theorem closed_bucket_examples :
    headBucketMembers 0 32 32 0 = [0, 32] ∧
    headBucketMembers 1 31 32 0 = [] ∧
    headBucketMembers 31 63 32 31 = [31, 63] := by decide

end Cost.Cases
