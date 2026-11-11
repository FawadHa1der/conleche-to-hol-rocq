(** Successful actual packed guard derives both32-bit key bounds before
    entering the original persistent-first lookup protocol. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode
  AguaLArenaPackedInternPrepare AguaLArenaPairLevelInternCode.
Import X64Words AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode
  AguaLArenaPackedInternPrepare AguaLArenaPairLevelInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternPrepare.
Local Opaque U W.
Theorem pair_level_intern_prepare p k findName pushName pb sb s r final :
  step p k (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  step p k (pairLevelInternTail findName pushName pb sb)
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1)))=Ok (r,final).
Proof.
  intro Run; change (step p k (Seq packedGuard (pairLevelInternTail findName pushName pb sb))
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1)))=Ok (r,final)) in Run.
  set (start:=setLoc s 2 (fnvPair (locals s 0) (locals s 1))) in *.
  cbn [step] in Run; destruct (step p k packedGuard start) as [[signal after]|err] eqn:Guard;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_guard_success p k start signal after Guard) as [Signal [State [A B]]]; subst signal after.
  exact (conj A (conj B Run)).
Qed.
Print Assumptions pair_level_intern_prepare.
End AguaLArenaPairLevelInternPrepare.
