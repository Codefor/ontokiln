import crates.pack.src.v4.matching_kernel.BitmapProof

open AssertionBitmap

theorem partial_byte : [0,1,7,8,9,16,17].map byteCount = [0,1,1,1,2,2,3] := by decide
