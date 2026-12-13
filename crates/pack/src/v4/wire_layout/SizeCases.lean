import crates.pack.src.v4.wire_layout.Spec

open PackWire

theorem byte_boundary : bodyBytes 0 0 0 0 0 = 56 ∧ bodyBytes 0 8 0 0 0 = 345 ∧
    bodyBytes 0 9 0 0 0 = 382 := by decide
