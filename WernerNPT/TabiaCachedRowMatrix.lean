import Mathlib.Data.Matrix.Basic

namespace WernerNPT.Tabia

private def hexDigit (b : UInt8) : Nat :=
  if b.toNat<58 then b.toNat-48 else b.toNat-87

private def packedInteger (bytes : ByteArray) (width position : ℕ) : ℤ :=
  let u := (List.range width).foldl (fun a j => 16*a + hexDigit bytes[position*width+j]!) 0
  let half := 2^(4*width-1)
  if u<half then (u : ℤ) else (u : ℤ) - (2*half : ℕ)

/-- Decode the complete row array before starting matrix multiplication. -/
@[noinline] def tabiaDecodeIntegerRows (cols width : ℕ) (encoded : Array String) : Array (Array ℤ) :=
  encoded.map fun line =>
    let bytes := line.toUTF8
    Array.ofFn (fun j : Fin cols => packedInteger bytes width j.val)

/-- Matrix entries are read from an already decoded array. -/
@[noinline] def tabiaMatrixOfIntegerRows (rows cols : ℕ) (data : Array (Array ℤ)) :
    Matrix (Fin rows) (Fin cols) ℤ :=
  Matrix.of fun i j => (data[i.val]!)[j.val]!

end WernerNPT.Tabia
