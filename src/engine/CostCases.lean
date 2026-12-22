import src.engine.Cost

namespace Cost.Cases

theorem bounds : work true 0 0 = 0 ∧ work true 1 1 = 3 ∧
    work true 8 0 = 8 ∧ work true 9 0 = 10 ∧ work false 9 9 = 9 ∧
    work true 10000000 100 = 150 ∧ work true 100000000 100 = 156 := by decide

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

end Cost.Cases
