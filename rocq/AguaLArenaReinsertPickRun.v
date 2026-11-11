(** Complete successful kpickB, including its actual budget failure gate;
    only the concrete already-proved hash/home code is used. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaGrowHash
  AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead AguaLArenaReinsertPickCode.
Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaGrowHash
  AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead AguaLArenaReinsertPickCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPickRun.
Local Opaque U W add sub mul.
Theorem pick_head_success p k s r t : step p k pickHead s=Ok (r,t) ->
  U (locals s 8)<>0 /\ r=Normal /\ t=pickHeadState s.
Proof.
  cbn [pickHead step evalC evalE evalCmp evalBin bind]; unfold eqb; rewrite zero_unsigned.
  destruct (U (locals s 8)=?0) eqn:Budget; cbn [bind]; [discriminate|].
  intro Run; injection Run as Signal State; apply Z.eqb_neq in Budget; split; [exact Budget|]; split; symmetry; assumption.
Qed.
Lemma top_ready_tail p k sa kind tail s :
  step p k (Seq (topKey sa) (Seq (growHashCode kind) (Seq (Assign 12 topHomeExpr) tail))) s=
  step p k (Seq (topReadyCode sa kind) tail) s.
Proof.
  cbn [topReadyCode step]; destruct (step p k (topKey sa) s) as [[signal mid]|err];
    cbn [bind]; [destruct signal; cbn [bind]|]; try reflexivity.
  rewrite grow_hash_run; reflexivity.
Qed.
Lemma pick_body_split p k sa kind s : step p k (pickBody sa kind) s=
  step p k (Seq pickHead (Seq (topReadyCode sa kind) (Assign 13 (Const (W 0))))) s.
Proof.
  cbn [pickBody pickHead step evalC evalE evalCmp evalBin bind].
  destruct (eqb (locals s 8) (W 0)); cbn [bind]; [reflexivity|].
  exact (top_ready_tail p k sa kind (Assign 13 (Const (W 0))) (pickHeadState s)).
Qed.
Theorem pick_body_success p k sa kind s r t : step p k (pickBody sa kind) s=Ok (r,t) ->
  U (locals s 8)<>0 /\ r=Normal /\ t=pickState sa kind s.
Proof.
  intro Run; rewrite pick_body_split in Run; cbn [step] in Run.
  destruct (step p k pickHead s) as [[signal mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  destruct (pick_head_success p k s signal mid Head) as [Budget [Signal State]]; subst signal mid.
  destruct (step p k (topReadyCode sa kind) (pickHeadState s)) as [[signal mid]|err] eqn:Prepare;
    cbn [bind] in Run; [|discriminate].
  destruct (top_ready_success p k sa kind (pickHeadState s) signal mid Prepare) as [Signal State]; subst signal mid.
  cbn [step evalE bind] in Run; injection Run as Signal State; split; [exact Budget|]; split; symmetry; assumption.
Qed.
Print Assumptions pick_body_success.
End AguaLArenaReinsertPickRun.
