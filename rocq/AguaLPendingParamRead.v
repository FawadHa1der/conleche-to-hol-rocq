(** A successful lv_node returning tag four reads either a guarded
    parameter record or an actual three-word temporary in array 192.
    No width assumption is made about the incoming handle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet AguaLPendingExprRows AguaLPendingParamRows
  AguaLPendingWorkerLevelRead AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamRead.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module R := AguaLPendingParamRows.

Definition high := Compare Ne (Binary BShr (Var 0) (Const (W 32))) (Const (W 0)).
Definition start h := sub h (W 4294967296).
Definition limit := Compare Ult (Ld64 1 (Const (W 192))) (Binary BAdd (Var 1) (Const (W 3))).
Definition outside := Compare Ule
  (Ld64 1 (Binary BAdd (Const (W 14)) (Var 3))) (Var 4).
Definition Temp m h x :=
  evalC high (State m (localsInit [h])) = Ok true /\
  evalC limit (State m (localsInit [h;start h])) = Ok false /\
  ld64 m (tier0 192) (start h) = Ok (W 4) /\
  ld64 m (tier0 192) (add (start h) (W 1)) = Ok x /\
  exists y, ld64 m (tier0 192) (add (start h) (W 2)) = Ok y.
Lemma code : lookup P "lv_node" = Some AguaCheckerSourceFn0987.
Proof. reflexivity. Qed.

Lemma tag0 : X64Words.eqb (W 0) (W 4) = false.
Proof. reflexivity. Qed.
Lemma tag1 : X64Words.eqb (W 1) (W 4) = false.
Proof. reflexivity. Qed.
Lemma tag2 : X64Words.eqb (W 2) (W 4) = false.
Proof. reflexivity. Qed.
Lemma tag3 : X64Words.eqb (W 3) (W 4) = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub ld64 ldc run exec invoke X64Words.eqb.
Lemma row m h i x :
  evalC (E.Closed 0) (State m (localsInit [E.Tier h])) = Ok false ->
  evalC outside (State m (localsInit [W 0;W 0;W 0;E.Tier h;i])) = Ok false ->
  ld64 m (tierA 14 (E.Tier h)) i = Ok x -> R.Row m (E.Tier h) i x.
Proof.
  intros Open Count Read. split;[exact (E.small h)|].
  split;[exact (E.active _ _ Open)|]. split;[|exact Read].
  cbn [outside evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
  destruct (ld64 m (tier0 1) (add (W 14) (E.Tier h))) as [n|err] eqn:Size;
    cbn [bind] in Count; [|discriminate].
  injection Count as Bound. rewrite (front_id_ld64 _ _ _ _ Size).
  exact (proj1 (Z.leb_gt _ _) Bound).
Qed.

Lemma temp k m h r t :
  evalC high (State m (localsInit [h])) = Ok true ->
  step P (exec P k)
    (Seq (Assign 1 (Binary BSub (Var 0) (Const (W 4294967296))))
      (Seq (Ite limit (Stop (Const (W 0))) Skip)
        (Return [Ld64 192 (Var 1); Ld64 192 (Binary BAdd (Var 1) (Const (W 1)));
          Ld64 192 (Binary BAdd (Var 1) (Const (W 2)))])))
    (State m (localsInit [h])) = Ok (r,t) ->
  hd (W 0) (retVal r) = W 4 -> Temp m h (hd (W 0) (tl (retVal r))).
Proof.
  intros High Run Tag.
  destruct (E.assign _ _ _ _ _ _ _ Run) as (j & Index & Tail).
  change (Ok (start h) = Ok j) in Index. injection Index as Eq. subst j.
  destruct (E.guard _ _ _ _ _ _ Tail) as [Count Read].
  change (bind (bind (ld64 m (tier0 192) (start h)) (fun tag =>
    bind (bind (ld64 m (tier0 192) (add (start h) (W 1))) (fun x =>
      bind (bind (ld64 m (tier0 192) (add (start h) (W 2))) (fun y => Ok [y]))
        (fun ys => Ok (x::ys)))) (fun xs => Ok (tag::xs))))
        (fun vs => Ok (Returned vs,setLoc (State m (localsInit [h])) 1 (start h))) = Ok (r,t)) in Read.
  destruct (ld64 m (tier0 192) (start h)) as [tag|err] eqn:A;[|discriminate].
  destruct (ld64 m (tier0 192) (add (start h) (W 1))) as [x|err] eqn:B;[|discriminate].
  destruct (ld64 m (tier0 192) (add (start h) (W 2))) as [y|err] eqn:D;[|discriminate].
  injection Read as Flag Last. subst r. change (tag = W 4) in Tag. subst tag.
  split;[exact High|]. split;[exact Count|]. split;[exact A|]. split;[exact B|]. exists y. exact D.
Qed.

Lemma different k tag es s r t :
  step P (exec P k) (Return (Const tag::es)) s = Ok (r,t) ->
  hd (W 0) (retVal r) = W 4 -> X64Words.eqb tag (W 4) = false -> False.
Proof.
  cbn [step evalArgs evalE bind].
  destruct (evalArgs es s);[|discriminate].
  intros Run Head Other. injection Run as Flag Last. subst r.
  exact (proj1 (X64Words.eqb_false _ _) Other Head).
Qed.
Local Ltac bypass H Tag Other :=
  let Yes := fresh "Yes" in let Rest := fresh "Rest" in
  destruct (E.choose _ _ _ _ _ _ _ H eq_refl) as [[_ Yes]|[_ Rest]];
  [exfalso;exact (different _ _ _ _ _ _ (proj2 (E.guard _ _ _ _ _ _ Yes)) Tag Other)
  |clear H;rename Rest into H].

Lemma param_case k s r t :
  step P (exec P k)
    (Seq (Ite outside (Stop (Const (W 0))) Skip)
      (Return [Const (W 4);Ld64T 14 (Var 3) (Var 4);Const (W 0)])) s = Ok (r,t) ->
  evalC outside s = Ok false /\
  ld64 (heap s) (tierA 14 (locals s 3)) (locals s 4) = Ok (hd (W 0) (tl (retVal r))).
Proof.
  intro Run. destruct (E.guard _ _ _ _ _ _ Run) as [Count Read]. split; [exact Count|].
  cbn [step evalArgs evalE bind] in Read.
  destruct (ld64 (heap s) (tierA 14 (locals s 3)) (locals s 4)) as [v|err];
    cbn [bind] in Read;[|discriminate]. injection Read as Eq End. subst r. reflexivity.
Qed.

Theorem source k h s vs t :
  invoke P (exec P k) "lv_node" [h] s = Ok (vs,t) ->
  hd (W 0) vs = W 4 ->
  (exists u i, R.Row (heap s) u i (hd (W 0) (tl vs))) \/
    Temp (heap s) h (hd (W 0) (tl vs)).
Proof.
  intros Call Tag.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call) as (r & last & Body & Values & End).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0987] in Body.
  destruct (E.choose _ _ _ _ _ _ _ Body eq_refl) as [[Test Raw]|[_ Nodes]].
  - right. exact (temp k (heap s) h _ _ Test Raw Tag).
  - left. destruct (E.assign _ _ _ _ _ _ _ Nodes) as (kind & _ & A).
    destruct (E.assign _ _ _ _ _ _ _ A) as (u & Tier & B).
    change (Ok (E.Tier h) = Ok u) in Tier. injection Tier as Eq. subst u.
    destruct (E.assign _ _ _ _ _ _ _ B) as (i & _ & C).
    destruct (E.guard _ _ _ _ _ _ C) as [Open D].
    bypass D Tag tag0. bypass D Tag tag1. bypass D Tag tag2. bypass D Tag tag3.
    destruct (E.choose _ _ _ _ _ _ _ D eq_refl) as [[_ Yes]|[_ Error]].
    + destruct (param_case _ _ _ _ Yes) as [Count Load].
      exists (E.Tier h),i. exact (row (heap s) h i _ Open Count Load).
    + discriminate Error.
Qed.
End AguaLPendingParamRead.
Print Assumptions AguaLPendingParamRead.source.
