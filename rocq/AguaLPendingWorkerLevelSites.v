(** Scope at each level-interner site. Only the four inference
    procedures can require external evidence. The lv_intern and
    str_param_sort obligations are discharged using actual calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelMetadataSemantics AguaLArenaNameLevelInvariant
  AguaLPendingRomTrees AguaLPendingPinReadLevel AguaLPendingPinLevelPath
  AguaLPendingWorkerLevelRead AguaLPendingGraphState AguaLPendingWorkerGraphCode
  AguaLPendingWorkerLeafEffects AguaCheckerSourceProgram AguaCheckerSourcePart030
  AguaCheckerSourcePart048.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelMetadataSemantics AguaLArenaNameLevelInvariant
  AguaLPendingRomTrees AguaLPendingGraphState AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLevelSites.
Local Notation P := AguaCheckerSourceProgram.
Module R := AguaLPendingWorkerLevelRead.
Module E := AguaLPendingWorkerLeafEffects.

Definition child f := existsb (String.eqb f) ["intern_succ";"intern_max";"intern_imax"].
Definition needed f := existsb (String.eqb f)
  ["infer_body";"infer_body_io";"infer_forall_io";"infer_pis_leaf"].
Fixpoint free c := match c with
  | Seq a b | Ite _ a b => free a && free b
  | While _ a => free a
  | Call _ f _ => negb (child f)
  | _ => true
end.
Definition basic f := needed f || String.eqb f "lv_intern" || String.eqb f "str_param_sort".
Definition check (p : program) := forallb (fun e =>
  (negb (ordinary (fst e)) || basic (fst e) || free (body (snd e))) &&
  (negb (hidden (fst e)) || free (body (snd e)))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma str_code : lookup P "str_param_sort" = Some AguaCheckerSourceFn1550.
Proof. reflexivity. Qed.

Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  (ordinary f = true -> basic f || free (body fd) = true) /\
  (hidden f = true -> free (body fd) = true).
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    apply andb_true_iff in Head as [A B]. split.
    + intro Yes. rewrite Yes in A. exact A.
    + intro Yes. rewrite Yes in B. exact B.
  - exact (IH Tail owner fd Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram invoke exec U W.
Fixpoint Scope (k:nat) c (s:state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => free a = true
  | Call _ f args => child f = true ->
      forall xs, evalArgs args s = Ok xs -> forall h, In h xs -> E.Present (heap s) h
  | _ => True
end.
Definition At owner n c s := needed owner = true \/
  match n with O => True | Datatypes.S k => Scope k c s end.
Lemma trivial k c s : free c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [free] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _;exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros Child. rewrite Child in Safe. discriminate.
Qed.
Lemma physical g m h : Ready g m -> Has g h -> E.Present m h.
Proof.
  intros [_ Stores] [tree Reading].
  destruct (level_denotes_view _ _ _ _ _ Reading) as (n & d & View).
  exists n. rewrite (physical_level_view_stores _ _ _ Stores),View. reflexivity.
Qed.

Lemma lv k s g : Ready g (heap s) -> Scope k (body AguaCheckerSourceFn0982) s.
Proof.
  intro Good. cbn [body AguaCheckerSourceFn0982].
  split; [apply trivial;reflexivity|]. intros u Head.
  rewrite <- (R.node _ _ _ _ _ Head) in Good.
  split; [apply trivial;reflexivity|].
  intros next Zero. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Zero eq_refl) as Back. subst next.
  split; [apply trivial;reflexivity|].
  intros next Param. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Param eq_refl) as Back. subst next.
  split; [apply trivial;reflexivity|]. intros x GetA.
  destruct (R.first _ _ _ _ _ (R.read k) Good GetA) as (ga & ReadyA & _ & A).
  split.
  { split; [|exact I]. split; [|intros;apply trivial;reflexivity].
    intros _ xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    intros h [Eq|[]]. subst h. exact (physical _ _ _ ReadyA A). }
  intros next SuccCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ SuccCase eq_refl) as Back. subst next.
  split; [apply trivial;reflexivity|]. intros y GetB.
  destruct (R.second _ _ _ _ _ (R.read k) ReadyA A GetB) as (gb & ReadyB & _ & A' & B).
  split.
  { split; [|exact I]. split; [|intros;apply trivial;reflexivity].
    intros _ xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
    intros h [Eq|[Eq|[]]]; subst h; [exact (physical _ _ _ ReadyB A')|exact (physical _ _ _ ReadyB B)]. }
  intros next MaxCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ MaxCase eq_refl) as Back. subst next.
  split; [apply trivial;reflexivity|].
  intros next StopCase. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ StopCase eq_refl) as Back. subst next.
  split; [|intros;apply trivial;reflexivity].
  intros _ xs Args. cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
  intros h [Eq|[Eq|[]]]; subst h; [exact (physical _ _ _ ReadyB A')|exact (physical _ _ _ ReadyB B)].
Qed.

Lemma str k s g : Ready g (heap s) -> Scope k (body AguaCheckerSourceFn1550) s.
Proof.
  intro Good. cbn [body AguaCheckerSourceFn1550].
  split; [apply trivial;reflexivity|]. intros u Head.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Head) as (xs & vs & mid & Args & Call & Last).
  cbn [evalArgs evalE bind] in Args. injection Args as Values. subst xs.
  destruct (param_value g k s _ vs mid Good Call) as (_ & h & Reply & next & After & _ & Value).
  subst vs u. split; [|intros;apply trivial;reflexivity].
  intros _ args Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Actual. subst args.
  intros x [Eq|[]]. subst x. exact (physical _ _ _ After Value).
Qed.

Lemma enter f n fd s y :
  ordinary f = true -> lookup P f = Some fd -> Observed y (heap s) ->
  At f n (body fd) s.
Proof.
  intros Active Find [[_ L G] _].
  destruct n as [|k]; [right;exact I|].
  pose proof (proj1 (closed _ checked _ _ Find) Active) as Which.
  apply orb_true_iff in Which as [Basic|Quiet]; [|right;exact (trivial _ _ _ Quiet)].
  unfold basic in Basic. apply orb_true_iff in Basic as [Earlier|Str].
  - apply orb_true_iff in Earlier as [Needed|Lv]; [left;exact Needed|].
    apply String.eqb_eq in Lv. subst f. rewrite R.code in Find. injection Find as Same. subst fd.
    right. exact (lv k s (lg y) (conj G L)).
  - apply String.eqb_eq in Str. subst f. rewrite str_code in Find. injection Find as Same. subst fd.
    right. exact (str k s (lg y) (conj G L)).
Qed.
End AguaLPendingWorkerLevelSites.
