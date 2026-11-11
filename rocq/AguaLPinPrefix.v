(** Exact byte-comparison body used by pb_check.  The input array and ROM
    bytes are parameters here; the concrete instance checks both literals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinPrefix.

Definition pinMismatch a data := Compare Ne (Ld8 a (Var 0)) (Ldc data (Var 0)).
Definition pinStep a data := Seq (guard (W 0) (pinMismatch a data))
  (Assign 0 (Binary BAdd (Var 0) (Const (W 1)))).
Definition pinLoop a data := While
  (Compare Ult (Var 0) (Const (W (Z.of_nat (List.length data))))) (pinStep a data).
Definition pinBody a data := Seq
  (guard (W 0) (Compare Ult (Len8 a) (Const (W (Z.of_nat (List.length data))))))
  (Seq (pinLoop a data) (Return [Const (W 0)])).
Definition pinFunction a data := FunDecl 0 1 (pinBody a data).

Lemma byte_word_injective b c : W (UB b)=W (UB c) -> b=c.
Proof.
  intro Same; apply (f_equal U) in Same; rewrite !U_W in Same.
  pose proof (UB_range b) as B; pose proof (UB_range c) as C.
  rewrite !Z.mod_small in Same by (unfold wordModulus; lia).
  apply (unsigned_injective 8); exact Same.
Qed.

Lemma pin_mismatch_false a data s : evalC (pinMismatch a data) s=Ok false ->
  exists b, getZ (bytes (heap s) a) (U (locals s 0))=Some b /\
    getZ data (U (locals s 0))=Some b.
Proof.
  unfold pinMismatch; cbn [evalC evalE bind].
  unfold ld8,ldc,mapResult,checked,bind.
  destruct (getZ (bytes (heap s) a) (U (locals s 0))) as [b|] eqn:Input;
    cbn [bind]; [|discriminate].
  destruct (getZ data (U (locals s 0))) as [c|] eqn:ROM;
    cbn [bind]; [|discriminate].
  intro Pass; injection Pass as Pass; apply negb_false_iff in Pass.
  apply eqb_spec in Pass; apply byte_word_injective in Pass; subst c.
  exists b; auto.
Qed.

Lemma pin_step_success p k a data s r t : step p k (pinStep a data) s=Ok (r,t) ->
  r=Normal /\ t=setLoc s 0 (add (locals s 0) (W 1)) /\
  getZ (bytes (heap s) a) (U (locals s 0))=getZ data (U (locals s 0)).
Proof.
  unfold pinStep; cbn [step guard].
  destruct (evalC (pinMismatch a data) s) as [b|e] eqn:Test;
    cbn [bind]; [|discriminate].
  destruct b; cbn [step evalE bind evalBin]; [discriminate|].
  intro Run; inversion Run; subst r t; split; [reflexivity|split; [reflexivity|]].
  destruct (@pin_mismatch_false a data s Test) as [value [Input ROM]]; congruence.
Qed.

Lemma pin_next_unsigned w limit : limit < wordModulus -> U w < limit ->
  U (add w (W 1))=U w+1.
Proof.
  intros Limit Index; rewrite add_unsigned.
  change (U (W 1)) with 1.
  rewrite Z.mod_small; [reflexivity|pose proof (U_range w); lia].
Qed.

Print Assumptions pin_step_success.
End AguaLPinPrefix.
