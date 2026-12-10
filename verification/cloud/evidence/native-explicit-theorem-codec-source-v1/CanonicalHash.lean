/- Uncompiled source candidate under the unchanged eleven-import audit frame.
   No invocation, environment lookup, file IO or provider claim is present. -/
namespace ConLeche.NativeExplicitAuditV1.Codec
open Lean

private def chars (s : String) : List Char :=
  (s.foldl (fun acc ch => ch :: acc) []).reverse

private def charsLT : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: restA, b :: restB =>
    if a.toNat < b.toNat then true
    else if b.toNat < a.toNat then false
    else charsLT restA restB

private def insertField (x : String × Json) : List (String × Json) → List (String × Json)
  | [] => [x]
  | y :: ys => if charsLT (chars x.1) (chars y.1) then x :: y :: ys
                else y :: insertField x ys

private def sortFields : List (String × Json) → List (String × Json)
  | [] => []
  | x :: xs => insertField x (sortFields xs)

private def escapeChar (out : String) (ch : Char) : String :=
  let n := ch.toNat
  if n == 34 then out ++ "\\\""
  else if n == 92 then out ++ "\\\\"
  else if n == 8 then out ++ "\\b"
  else if n == 9 then out ++ "\\t"
  else if n == 10 then out ++ "\\n"
  else if n == 12 then out ++ "\\f"
  else if n == 13 then out ++ "\\r"
  else if n < 32 then
    ((out ++ "\\u00").push (Nat.digitChar (n / 16))).push (Nat.digitChar (n % 16))
  else out.push ch

def quoteString (s : String) : String :=
  (s.foldl escapeChar "\"") ++ "\""

partial def canonical : Json → Except String String
  | .null => return "null"
  | .bool true => return "true"
  | .bool false => return "false"
  | .num _ => throw "Numeric JSON is forbidden; use canonical decimal strings"
  | .str s => return quoteString s
  | .arr values => do
    let mut out := "["
    let mut separator := ""
    for value in values do
      out := out ++ separator ++ (← canonical value)
      separator := ","
    return out ++ "]"
  | .obj values => do
    let entries := sortFields (values.foldl (fun acc key value => (key, value) :: acc) [])
    let mut out := "{"
    let mut separator := ""
    for (key, value) in entries do
      out := out ++ separator ++ quoteString key ++ ":" ++ (← canonical value)
      separator := ","
    return out ++ "}"

private def initialHash : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr (x amount : UInt32) : UInt32 :=
  (x >>> amount) ||| (x <<< (32 - amount))

private def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
private def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
private def large0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
private def large1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
private def choose (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
private def majority (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def block (state : Array UInt32) (bytes : Array UInt8) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := #[]
  for i in [0:16] do
    let offset := 4 * i
    let b0 := UInt32.ofNat bytes[offset]!.toNat
    let b1 := UInt32.ofNat bytes[offset + 1]!.toNat
    let b2 := UInt32.ofNat bytes[offset + 2]!.toNat
    let b3 := UInt32.ofNat bytes[offset + 3]!.toNat
    words := words.push ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    words := words.push (small1 words[i - 2]! + words[i - 7]! + small0 words[i - 15]! + words[i - 16]!)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [0:64] do
    let t1 := h + large1 e + choose e f g + roundConstants[i]! + words[i]!
    let t2 := large0 a + majority a b c
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
           state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

private def hexWord (value : UInt32) : String := Id.run do
  let mut out := ""
  for i in [0:8] do
    out := out.push (Nat.digitChar ((value.toNat / 16 ^ (7 - i)) % 16))
  return out

def sha256Bytes (input : ByteArray) : Except String String := do
  let length := input.size
  if length ≥ 2 ^ 61 then throw "SHA-256 input bit length exceeds 64-bit field"
  let mut padded := input.data.push 128
  let zeros := (56 + 64 - ((length + 1) % 64)) % 64
  for _ in [0:zeros] do padded := padded.push 0
  for i in [0:8] do
    padded := padded.push (UInt8.ofNat (((length * 8) / 2 ^ (8 * (7 - i))) % 256))
  let mut state := initialHash
  for i in [0:padded.size / 64] do
    state := block state (padded.extract (64 * i) (64 * i + 64))
  let mut out := ""
  for word in state do out := out ++ hexWord word
  return out

def sha256String (input : String) : Except String String := sha256Bytes input.toUTF8

def canonicalSha256 (value : Json) : Except String String := do
  sha256String (← canonical value)

end ConLeche.NativeExplicitAuditV1.Codec
