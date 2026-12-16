(** All seven producers and consumers for the two EREC-based calls of
    lvl_eq_c. The dispatch policy checks the remaining program bodies. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLPendingMissTables
  AguaLPendingMissScope AguaLPendingLqPath AguaLPendingPool AguaCheckerSourceProgram
  AguaCheckerSourcePart000 AguaCheckerSourcePart016 AguaCheckerSourcePart024 AguaCheckerSourcePart044.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPendingMissTables
  AguaLPendingMissScope AguaLPendingLqPath AguaLPendingPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissRoutes.
Local Notation P := AguaCheckerSourceProgram.

Definition special o := existsb (String.eqb o)
  ["and_rescue_slots";"infer_proj";"reduce_proj_core";"reduce_proj_head";
   "reduce_proj_fire";"fire_ok";"infer_proj_at"].
Definition policy (p:program) := forallb
  (fun e => special (fst e) || plain (fst e) (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> plain o (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other; [discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Lemma rescue_code : lookup P "and_rescue_slots" = Some AguaCheckerSourceFn0021.
Proof. reflexivity. Qed.
Lemma infer_code : lookup P "infer_proj" = Some AguaCheckerSourceFn0772.
Proof. reflexivity. Qed.
Lemma core_code : lookup P "reduce_proj_core" = Some AguaCheckerSourceFn1418.
Proof. reflexivity. Qed.
Lemma head_code : lookup P "reduce_proj_head" = Some AguaCheckerSourceFn1420.
Proof. reflexivity. Qed.
Lemma reduce_code : lookup P "reduce_proj_fire" = Some AguaCheckerSourceFn1419.
Proof. reflexivity. Qed.
Lemma fire_code : lookup P "fire_ok" = Some AguaCheckerSourceFn0512.
Proof. reflexivity. Qed.
Lemma at_code : lookup P "infer_proj_at" = Some AguaCheckerSourceFn0773.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add run exec invoke.

Lemma read m o k i j out s :
  Row m (locals s i) ->
  Scope m o k (Call out "lvl_eq_c" [Ld64 136 (Binary BAdd (Var i) (Const (W 8)));Var j]) s.
Proof.
  intros Ptr vs Args. cbn [evalArgs evalE evalBin bind] in Args.
  destruct (ld64 (heap s) (tier0 136) (add (locals s i) (W 8))) as [x|err] eqn:Read;
    [|discriminate].
  injection Args as Same. subst vs. split;[intros a R;discriminate R|].
  intros _ FrameAt. exists (locals s i). split;[exact Ptr|].
  unfold ld64 in Read. rewrite (FrameAt (tier0 136) (or_introl eq_refl)) in Read. exact Read.
Qed.
Local Ltac step_call := apply skip_call;[reflexivity|intros ? ?].
Local Ltac step_guard := apply guard;[reflexivity|reflexivity|].
Local Ltac step_assign := apply assign;intro.
Local Ltac call_ptr Ptr :=
  split;[|intros;apply usual;reflexivity];
  let vs := fresh "values" in let A := fresh "Args" in
  let i := fresh "i" in let R := fresh "R" in let N := fresh "NotUsed" in
  intros vs A;cbn [evalArgs evalE bind] in A;injection A as E;subst vs;
  split;[intros i R;injection R as Eq;subst i;exact Ptr|intro N;discriminate N].
Local Ltac produced :=
  let ptr := fresh "Ptr" in let t := fresh "after" in let vs := fresh "out" in
  apply producer;[reflexivity|reflexivity|reflexivity|intros t vs ptr];
  call_ptr ptr.

Lemma rescue m k s : Scope m "and_rescue_slots" k (body AguaCheckerSourceFn0021) s.
Proof.
  cbn [body AguaCheckerSourceFn0021]. step_call. step_assign.
  split;[|intros;exact I]. intros j u. produced.
Qed.
Lemma infer m k s : Scope m "infer_proj" k (body AguaCheckerSourceFn0772) s.
Proof.
  cbn [body AguaCheckerSourceFn0772].
  apply either_call;[reflexivity|intros ? ?]. step_call. step_call.
  step_guard. step_assign. step_assign. step_guard. step_guard.
  step_assign. step_assign. produced.
Qed.
Lemma core m k s : Scope m "reduce_proj_core" k (body AguaCheckerSourceFn1418) s.
Proof.
  cbn [body AguaCheckerSourceFn1418]. step_assign. step_call. produced.
Qed.
Lemma head m k s : Row m (locals s 3) ->
  Scope m "reduce_proj_head" k (body AguaCheckerSourceFn1420) s.
Proof.
  intro Ptr. cbn [body AguaCheckerSourceFn1420]. step_call. step_guard.
  step_assign. step_assign. step_guard. step_guard. step_assign. step_assign. call_ptr Ptr.
Qed.
Lemma reduce m k s : Row m (locals s 3) ->
  Scope m "reduce_proj_fire" k (body AguaCheckerSourceFn1419) s.
Proof.
  intro Ptr. cbn [body AguaCheckerSourceFn1419]. step_call. step_call. call_ptr Ptr.
Qed.
Lemma fire m k s : Row m (locals s 0) ->
  Scope m "fire_ok" k (body AguaCheckerSourceFn0512) s.
Proof.
  intro Ptr. cbn [body AguaCheckerSourceFn0512]. step_call.
  split;[apply read;exact Ptr|intros;apply usual;reflexivity].
Qed.
Lemma projection m k s : Row m (locals s 7) ->
  Scope m "infer_proj_at" k (body AguaCheckerSourceFn0773) s.
Proof.
  intro Ptr. cbn [body AguaCheckerSourceFn0773]. step_assign. step_call.
  step_guard. step_guard. step_call. step_guard. step_call.
  split;[apply read;exact Ptr|intros;apply usual;reflexivity].
Qed.

Lemma bodies m o fd k t vs :
  lookup P o = Some fd -> input m o vs ->
  Scope m o k (body fd) (State t (localsInit vs)).
Proof.
  intros Lookup Args. destruct (special o) eqn:E.
  2: { apply usual. exact (closed _ checked _ _ Lookup E). }
  unfold special in E. apply existsb_exists in E as [f [Names Same]].
  apply String.eqb_eq in Same. subst o.
  destruct Names as [F|[F|[F|[F|[F|[F|[F|[]]]]]]]];subst f.
  - rewrite rescue_code in Lookup. injection Lookup as H. subst fd. apply rescue.
  - rewrite infer_code in Lookup. injection Lookup as H. subst fd. apply infer.
  - rewrite core_code in Lookup. injection Lookup as H. subst fd. apply core.
  - rewrite head_code in Lookup. injection Lookup as H. subst fd. apply head. exact (Args 3%nat eq_refl).
  - rewrite reduce_code in Lookup. injection Lookup as H. subst fd. apply reduce. exact (Args 3%nat eq_refl).
  - rewrite fire_code in Lookup. injection Lookup as H. subst fd. apply fire. exact (Args 0%nat eq_refl).
  - rewrite at_code in Lookup. injection Lookup as H. subst fd. apply projection. exact (Args 7%nat eq_refl).
Qed.
Definition AtFuel m o n c s := match n with O => True | Datatypes.S k => Scope m o k c s end.
Theorem path root fuel args m owner n c s :
  allowed root = true -> route root = None ->
  Reach root fuel args m owner n c s -> AtFuel m owner n c s.
Proof.
  intros Good No Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|]. refine (bodies m root fd k m args Lookup _).
    intros i R. rewrite No in R. discriminate.
  - exact (proj1 IH).
  - exact (proj2 IH mid (preserved _ _ _ _ _ _ _ _ Good Path) Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|]. exact (bodies _ _ _ _ _ _ Lookup (proj1 (IH vs Args))).
Qed.
End AguaLPendingMissRoutes.
