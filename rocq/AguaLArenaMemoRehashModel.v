(** The finite model of MemoLib.mrehashG, retaining word arithmetic and its
    failure when a free-slot probe is exhausted or finds a duplicate key. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaProbe
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaProbe
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashModel.
Definition memoSlotProbe array m key1 key2 epoch base count :=
  memoProbe (words m (tier0 array)) key1 key2 epoch base count (memoHome key1 key2 count) (W 0).
Definition memoRecordWord array m cursor offset := readWord m (tier0 array) (memoAddress cursor offset).
Definition memoRehashLive array m epoch cursor :=
  eqb (memoRecordWord array m cursor 0) epoch && negb (eqb (memoRecordWord array m cursor 1) (W 18446744073709551615)).
Fixpoint memoRehashFuel fuel array epoch base count cursor live m : option (mem*word) :=
  match fuel with
  | O=>Some(m,live)
  | Datatypes.S fuel=>if U cursor<?U base then
      if memoRehashLive array m epoch cursor then
        let key1:=memoRecordWord array m cursor 1 in
        let key2:=memoRecordWord array m cursor 2 in
        let value:=memoRecordWord array m cursor 3 in
        match memoSlotProbe array m key1 key2 epoch base count with
        | []=>None
        | flag::rest=>if eqb flag (W 0) then
            memoRehashFuel fuel array epoch base count (add cursor (W 1)) (add live (W 1))
              (memoMoveMemory array m (hd (W 0) rest) epoch key1 key2 value)
          else None
        end
      else memoRehashFuel fuel array epoch base count (add cursor (W 1)) live m
    else Some(m,live)
  end.
Definition memoRehash array epoch base count cursor live m :=
  memoRehashFuel (Z.to_nat (U base-U cursor)) array epoch base count cursor live m.
Local Opaque U W add mul eqb readWord.
Theorem memo_rehash_equation array epoch base count cursor live m :
  memoRehash array epoch base count cursor live m=
  if U cursor<?U base then
    if memoRehashLive array m epoch cursor then
      let key1:=memoRecordWord array m cursor 1 in
      let key2:=memoRecordWord array m cursor 2 in
      let value:=memoRecordWord array m cursor 3 in
      match memoSlotProbe array m key1 key2 epoch base count with
      | []=>None
      | flag::rest=>if eqb flag (W 0) then
          memoRehash array epoch base count (add cursor (W 1)) (add live (W 1))
            (memoMoveMemory array m (hd (W 0) rest) epoch key1 key2 value)
        else None
      end
    else memoRehash array epoch base count (add cursor (W 1)) live m
  else Some(m,live).
Proof.
  unfold memoRehash;destruct (U cursor<?U base) eqn:Less.
  - rewrite probe_budget_next by (apply Z.ltb_lt;exact Less);cbn [memoRehashFuel];rewrite Less;reflexivity.
  - apply Z.ltb_ge in Less;replace (Z.to_nat (U base-U cursor)) with 0%nat by lia;reflexivity.
Qed.
Theorem memo_rehash_done array epoch base count cursor live m : U base<=U cursor ->
  memoRehash array epoch base count cursor live m=Some(m,live).
Proof. intro Full;rewrite memo_rehash_equation,(proj2 (Z.ltb_ge _ _) Full);reflexivity. Qed.
Theorem memo_rehash_skip array epoch base count cursor live m :
  U cursor<U base -> memoRehashLive array m epoch cursor=false ->
  memoRehash array epoch base count cursor live m=memoRehash array epoch base count (add cursor (W 1)) live m.
Proof. intros Less Dead;rewrite memo_rehash_equation,(proj2 (Z.ltb_lt _ _) Less),Dead;reflexivity. Qed.
Theorem memo_rehash_move array epoch base count cursor live m slot depth :
  U cursor<U base -> memoRehashLive array m epoch cursor=true ->
  memoSlotProbe array m (memoRecordWord array m cursor 1) (memoRecordWord array m cursor 2) epoch base count=[W 0;slot;depth] ->
  memoRehash array epoch base count cursor live m=
  memoRehash array epoch base count (add cursor (W 1)) (add live (W 1))
    (memoMoveMemory array m slot epoch (memoRecordWord array m cursor 1)
      (memoRecordWord array m cursor 2) (memoRecordWord array m cursor 3)).
Proof. intros Less Live Free;rewrite memo_rehash_equation,(proj2 (Z.ltb_lt _ _) Less),Live;cbn beta zeta;rewrite Free,X64Words.eqb_refl;reflexivity. Qed.
Print Assumptions memo_rehash_equation.
End AguaLArenaMemoRehashModel.
