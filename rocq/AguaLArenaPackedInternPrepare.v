(** Successful source preparation derives both bounded keys and the exact
    hash/skip locals; scratch selection comes from the real control word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowHash
  AguaLArenaPackedGuard AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowHash
  AguaLArenaPackedGuard AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternPrepare.
Local Opaque U W evalBin eqb.
Theorem packed_guard_success p k s r final : step p k packedGuard s=Ok (r,final) ->
  r=Normal /\ final=s /\ U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296.
Proof.
  unfold packedGuard; cbn [step evalC evalCmp evalE bind].
  destruct (eqb (evalBin BShr (evalBin BOr (locals s 0) (locals s 1)) (W 32)) (W 0)) eqn:Guard;
    cbn [negb step evalE]; [|discriminate].
  intro Run; injection Run as Signal State; subst r final; apply eqb_spec in Guard.
  exact (conj eq_refl (conj eq_refl (packed_guard_bounds (locals s 0) (locals s 1) Guard))).
Qed.
Definition packedPrepared s (on:bool) :=
  let start:=setLoc (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) 3 (W 0) in
  if on then setLoc start 3 (packedSkip (locals s 0) (locals s 1)) else start.
Theorem packed_intern_prepare p k findName pushName pb sb s on r final :
  negb (eqb (readWord (heap s) (tier0 1) (W 1)) (W 0))=on ->
  step p k (packedInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  step p k (packedInternTail findName pushName pb sb) (packedPrepared s on)=Ok (r,final).
Proof.
  intros Open Run.
  change (step p k (Seq packedGuard (Seq (Assign 3 (Const (W 0)))
    (Seq (Ite packedOpen (Assign 3 packedSkipExpr) Skip) (packedInternTail findName pushName pb sb))))
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1)))=Ok (r,final)) in Run.
  set (hashed:=setLoc s 2 (fnvPair (locals s 0) (locals s 1))) in *.
  cbn [step] in Run.
  destruct (step p k packedGuard hashed) as [[signal after]|err] eqn:Check;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_guard_success p k hashed signal after Check) as [Signal [State [A B]]]; subst signal after.
  cbn [step evalE bind] in Run.
  destruct (evalC packedOpen (setLoc hashed 3 (W 0))) as [opened|err] eqn:Opened;
    cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply packed_open_read with (s:=setLoc hashed 3 (W 0)); assumption).
  subst opened; split; [exact A|split; [exact B|]].
  destruct on; cbn [step evalE packedSkipExpr bind] in Run.
  - exact Run.
  - exact Run.
Qed.
Print Assumptions packed_intern_prepare.
End AguaLArenaPackedInternPrepare.
