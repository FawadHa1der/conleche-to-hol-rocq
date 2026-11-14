(** Cursor-relative scalar escape decoding.  It records exactly how many
    bytes the physical decoder consumes, including malformed low lookahead. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import AguaLFrontHexScalar.
Import AguaLFrontHexScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeScalar.
Definition escapeSurScalar (fetch:Z->Z) high : Z*Z :=
 if (fetch 6=?92)&&((fetch 7=?117)&&((fetch 8=?100)||(fetch 8=?68))) then
 match hexScalar3(fetch 9)(fetch 10)(fetch 11) with
 | Some low=>if low<?3072 then (65533,6)
   else ((high mod 1024)*1024+(low mod 1024)+65536,12)
 | None=>(65533,6) end else (65533,6).
Definition escapeOneScalar (fetch:Z->Z) : option(Z*Z) :=
 let c:=fetch 1 in
 if (c=?34)||((c=?92)||(c=?47)) then Some(c,2)
 else if c=?98 then Some(8,2) else if c=?102 then Some(12,2)
 else if c=?110 then Some(10,2) else if c=?114 then Some(13,2)
 else if c=?116 then Some(9,2) else if negb(c=?117) then None
 else match hexScalar4(fetch 2)(fetch 3)(fetch 4)(fetch 5) with
 | None=>None
 | Some value=>if (value<?55296)||(57344<=?value) then Some(value,6)
   else if 56320<=?value then Some(65533,6)
   else Some(escapeSurScalar fetch value) end.
End AguaLFrontEscapeScalar.
