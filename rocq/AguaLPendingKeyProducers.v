(** Each of the substitution procedures returns an actually readable
    level. This covers recursive lv_intern, stamped sl_memo hits, and
    the miss route through lp_substl followed by lv_intern. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLEnvPromoteCv AguaLPendingWorkerGraphEffects AguaLPendingChildRead
  AguaLPendingKeyValues AguaLPendingKeyScope AguaLPendingKeySites
  AguaLPendingMemoSortHits AguaCheckerSourcePart029 AguaCheckerSourcePart030
  AguaCheckerSourcePart031 AguaCheckerSourcePart047 AguaCheckerSourcePart048
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLPendingWorkerGraphEffects AguaLPendingKeyScope AguaLPendingKeySites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyProducers.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module K := AguaLPendingKeyScope.
Module V := AguaLPendingKeyValues.
Module M := AguaLPendingMemoSortHits.

Lemma lp_code : lookup P "lp_go" = Some AguaCheckerSourceFn0941.
Proof. reflexivity. Qed.
Lemma sub_code : lookup P "lv_sub_int" = Some AguaCheckerSourceFn0992.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U ld64 set64 run exec invoke X64Words.eqb.

Lemma str k s : C.Good (heap s) ->
  Scope "str_param_sort" k (body AguaCheckerSourceFn1550) s
    (Tail "str_param_sort") (Tail "str_param_sort").
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1550].
  sequence. apply param;[left;reflexivity|exact Before|].
  cbv beta. intros vs t After A.
  sequence. apply succ;[exact (proj1 After)|exact A|].
  cbv beta. intros vs' t' _ B. do_sort B.
Qed.

Lemma level k s :
  Scope "lv_intern" k (body AguaCheckerSourceFn0982) s
    (Tail "lv_intern") (Tail "lv_intern").
Proof.
  cbn [body AguaCheckerSourceFn0982].
  do_call. intros nodeArgs nodeValues m _ _ After _ _.
  do_branch.
  { intros _. do_call. intros values vs t Eval Run Done _ _.
    change (Ok [] = Ok values) in Eval. injection Eval as Eq. subst values.
    pose proof (V.zero k (State m (localsInit [])) vs (State t (localsInit []))
      (proj1 After) Done
      (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)) as Read. do_finish Read. }
  intros _. do_branch.
  { intros _. sequence. apply param;[right;reflexivity|exact (proj1 After)|].
    cbv beta. intros vs t _ Read. do_finish Read. }
  intros _. do_output. intros av a First A. do_branch.
  { intros _. sequence. apply succ;[exact (proj1 First)|exact A|].
    cbv beta. intros vs t _ Read. do_finish Read. }
  intros _. do_output. intros bv b Second B.
  pose proof (C.preserve a b _ (proj1 First) Second A) as A'.
  do_branch.
  { intros _. sequence. apply pair;[left;reflexivity|exact (proj1 Second)|exact A'|exact B|].
    cbv beta. intros vs t _ Read. do_finish Read. }
  intros _. do_guard. intros _.
  sequence. apply pair;[right;reflexivity|exact (proj1 Second)|exact A'|exact B|].
  cbv beta. intros vs t _ Read. do_finish Read.
Qed.

Lemma sub k s :
  Scope "lv_sub_int" k (body AguaCheckerSourceFn0992) s
    (Tail "lv_sub_int") (Tail "lv_sub_int").
Proof.
  cbn [body AguaCheckerSourceFn0992].
  sequence. intros flag t Run _ _.
  cbn [step evalE bind] in Run.
  destruct (bound (W 192) (words (heap s) (tier0 1)));[|discriminate].
  injection Run as Eq Last. subst flag t. cbn [Exit].
  do_call. intros lpArgs lpResult lpHeap _ _ _ _ _.
  do_output. intros vs m _ Read. apply result_var. exact Read.
Qed.

Lemma memo k s :
  Scope "sl_memo" k (body AguaCheckerSourceFn1515) s
    (Tail "sl_memo") (Tail "sl_memo").
Proof.
  cbn [body AguaCheckerSourceFn1515].
  do_call. intros lookupArgs found m _ _ _ _ _. do_branch.
  { intros _ values Eval Hit _.
    change (bind (ld64 m (tier0 53)
      (add (mul (locals (setLocs (State m (locals s)) [5%nat;6%nat;7%nat] found) 6) (W 4)) (W 3)))
      (fun x => Ok [x]) = Ok values) in Eval.
    destruct (bind_ok Eval) as (x & Load & End).
    injection End as Eq. subst values. exact (Hit eq_refl eq_refl x Load). }
  intros _. do_output. intros replies a Sub A.
  do_guard. intros _. do_call. intros ? ? b _ _ Find _ _.
  do_call. intros ? ? t _ _ Put _ _.
  apply result_var. exact (C.preserve a t _ (proj1 Sub) (C.chain _ _ _ Find Put) A).
Qed.

Lemma other_guard o k test test' es reason s (Q B:state -> Prop) :
  returns o = false -> Q s ->
  Scope o k (Ite test (Seq (Ite test' (Stop (Const reason)) Skip) (Return es)) Skip) s Q B.
Proof.
  intros Clear Next. apply branch;[|intros _;exact Next].
  intros _. do_guard. intros _. apply ignore_return. exact Clear.
Qed.

Lemma lp k s :
  Scope "lp_go" k (body AguaCheckerSourceFn0941) s (Tail "lp_go") (Tail "lp_go").
Proof.
  cbn [body AguaCheckerSourceFn0941].
  do_guard. intros _. do_call. intros seedArgs seedResult seedHeap _ _ _ _ _. do_leave.
  do_assign. intros ? _ _. do_assign. intros ? _ _. do_assign. intros ? _ _.
  do_guard. intros _.
  sequence. apply other_guard;[reflexivity|cbv beta].
  sequence. apply other_guard;[reflexivity|cbv beta].
  do_branch.
  - intros _. do_guard. intros _. do_assign. intros ? _ _.
    do_output. intros vs t _ Read. do_leave.
    sequence. apply sort;[exact Read|cbv beta]. intro u.
    do_guard. intros _. apply ignore_return. reflexivity.
  - intros _. apply free;[reflexivity|reflexivity|intros;reflexivity|intros;reflexivity].
Qed.
End AguaLPendingKeyProducers.
Print Assumptions AguaLPendingKeyProducers.level AguaLPendingKeyProducers.memo.
