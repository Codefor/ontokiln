import crates.pack.src.v4.frame

open PackFrame

theorem commit_order : protocol [8,9] =
    [.magic, .version 4, .length 2, .digest [8,9], .bytes [8,9],
     .syncFile, .installNoReplace, .syncDirectory] := by rfl
