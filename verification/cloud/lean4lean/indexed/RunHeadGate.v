(** A computable sufficient condition for passivity. Inspect only
    constants on paths into applications and lambda bodies. An
    arbitrary Boolean filter may hide unrelated definitions from the
    check, provided every included body stays inside the filter. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence.
From Joint Require Import CallReader ArrowReader ArrowMachine PrefixMatch PrefixMatchBridge
  PrefixMatchInst PrefixMatchDelta PrefixMatchStream RunHeadDelta RunHeadReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Guard.
Variable allow : name -> bool.

Fixpoint covered (e:expr) : bool :=
  match e with
  | EConst n _ => allow n
  | EApp f x => covered f && covered x
  | ELam _ _ _ b => covered b
  | _ => true
  end.

Definition check_entry d :=
  if allow (decl_name d) then
    match decl_kind_of d with
    | DRecursor _ | DQuotient _ => false
    | DDefinition | DTheorem | DPrimitive _ =>
        match decl_value d with Some b => covered b | None => false end
    | _ => true
    end
  else true.

Definition gate ds e := covered e && forallb check_entry ds.

Lemma covered_lift e : forall n d, covered (lift n d e) = covered e.
Proof.
  induction e; intros k d; cbn [lift covered]; try reflexivity;
    now rewrite ?IHe1,IHe2.
Qed.

Lemma covered_subst x e : covered x = true -> forall d,
  covered e = true -> covered (subst d x e) = true.
Proof.
  intro ok. induction e; intros d h; cbn [subst covered] in *; try reflexivity; try assumption.
  - destruct (n =? d); [|reflexivity]. destruct d; [exact ok|now rewrite covered_lift].
  - apply andb_true_iff in h as [f a]. now rewrite (IHe1 _ f),(IHe2 _ a).
  - exact (IHe2 _ h).
Qed.

Lemma covered_raw e z : raw e z -> covered e = true -> covered z = true.
Proof.
  induction 1; cbn [covered]; rewrite andb_true_iff; intros [fn arg].
  - exact (covered_subst arg 0 fn).
  - now rewrite (IHraw fn),arg.
Qed.

Lemma covered_levels ps us e : covered (instantiate_levels ps us e) = covered e.
Proof.
  rewrite instantiate_levels_correct. induction e; cbn [subst_levels covered];
    try reflexivity; now rewrite ?IHe1,IHe2.
Qed.

Lemma covered_apps xs : forall h, covered (core_apps h xs) =
    (covered h && forallb covered xs).
Proof.
  induction xs as [|x xs ih]; intro h; [symmetry;apply andb_true_r|].
  change (covered (core_apps (EApp h x) xs) = (covered h && forallb covered (x::xs))).
  rewrite ih. cbn [covered forallb]. symmetry. apply andb_assoc.
Qed.

Lemma entry_ok ds n d :
  forallb check_entry ds = true -> allow n = true -> find_decl n ds = Some d ->
  inactive d /\ (transparent d -> forall b, decl_value d = Some b -> covered b = true).
Proof.
  intros ok hit find. destruct (lookup find) as [mem ->].
  rewrite forallb_forall in ok. specialize (ok d mem).
  unfold check_entry in ok. rewrite hit in ok. unfold inactive,transparent.
  destruct (decl_kind_of d); try discriminate; split; try exact I; try contradiction;
    intros _ b val; now rewrite val in ok.
Qed.

Lemma covered_jump ds ps e z : forallb check_entry ds = true ->
  jump ds ps e z -> covered e = true -> covered z = true.
Proof.
  intros ok [n us xs b op]. rewrite !covered_apps. cbn [covered].
  rewrite andb_true_iff. intros [hit rest].
  destruct (raw_delta op) as (d & v & found & clear_d & val & ->).
  destruct (proj1 (get_iff _ _ _ _ _) found) as [find _].
  rewrite covered_levels, (proj2 (entry_ok ok hit find) clear_d v val). exact rest.
Qed.

Theorem gate_passive ds ps e : gate ds e = true -> passive ds ps e.
Proof.
  unfold gate. rewrite andb_true_iff. intros [src ok] h path n us x xs d eq find.
  assert (out : covered h = true).
  { clear eq. induction path as [|a b _ ih step]; [assumption|].
    destruct step as [beta|delta].
    - exact (covered_raw beta ih).
    - exact (covered_jump ok delta ih). }
  rewrite eq,covered_apps in out. apply andb_true_iff in out as [hit _].
  exact (proj1 (entry_ok ok hit find)).
Qed.
End Guard.

From Joint Require Import BodyCalc BodyTyping BodyStream.

Lemma context_size ps bs G : CallReader.context ps bs = Some G -> length bs = length G.
Proof.
  revert G. induction bs as [|[a [v|]] bs ih]; intros G ctx; try discriminate.
  - injection ctx as <-. reflexivity.
  - cbn [CallReader.context] in ctx.
    destruct (read ps (length bs) a), (CallReader.context ps bs); try discriminate.
    injection ctx as <-. cbn. f_equal. exact (ih _ eq_refl).
Qed.

(** The syntactic grade supplies the type and actual public inference.
    The gate supplies the hypothesis for reflection of actual whnf.
    Neither test executes the reduction being certified. *)
Theorem checked_call ds tr A allow ps g G e ty :
  chunks ds -> certified ds tr A ->
  CallReader.context ps (bound_context g) = Some G -> VCtxWF A (length ps) G ->
  grade core_alpha_eq ds ps (bound_context g) e = Some ty -> gate allow ds e = true ->
  infer 2 ds ps g e = Accept ty /\
  exists X T, read ps (length G) e = Some X /\ read ps (length G) ty = Some T /\
    VHasType A (length ps) G X T /\
    forall fuel y, whnf fuel ds ps g e = Accept y ->
    core_unfold ds ps y = Accept None /\
    exists Y, read ps (length G) y = Some Y /\
      VWHNF A (length ps) vpat_empty G Y /\ VIsDefEq A (length ps) G X Y T.
Proof.
  intros formed state ctx wf graded ok.
  destruct (infer_fast 0 (proj1 (proj2 (recover state))) ctx graded)
    as (run & X & T & src & ty' & proof). rewrite (context_size ctx) in src,ty'.
  split; [assumption|]. exists X,T. split; [exact src|]. split; [exact ty'|].
  split; [exact proof|]. intros f y yes.
  assert (sg : slots g (length G)) by exact (context_slots ctx).
  destruct (public_sound formed state sg (gate_passive (ps:=ps) ok) src yes)
    as (done & Y & out & eq).
  split; [exact done|]. exists Y.
  exact (conj out (conj (proj1 (eq G)) (proj2 (eq G) T wf proof))).
Qed.

From Joint Require Import Singleton LimitDecl BodyChecks.

(** Existing mixed history with two inductive blocks and seven events.
    Here a theorem expands to a dependent, universe-instantiated
    two-argument identity call, then to a constructor. *)
Definition names n := name_mem n [pname; proofname; idname; specialized; hidden;
                                    Singleton.owner; Singleton.maker; LimitDecl.nameB].
Definition source := EConst specialized [].

Theorem mixed_budget fuel :
  gate names ds source = true /\
  whnf fuel ds [] empty_context source =
    if 2 <=? fuel then Accept (make one) else Decline OutOfFuel.
Proof. split; [reflexivity|]. destruct fuel as [|[|k]]; reflexivity. Qed.

Theorem mixed_typed :
  infer 2 ds [] empty_context source = Accept (target one) /\
  exists A X T Y, rebuild ds = Some A /\
    read [] 0 source = Some X /\ read [] 0 (target one) = Some T /\
    read [] 0 (make one) = Some Y /\ VWHNF A 0 vpat_empty [] Y /\
    VIsDefEq A 0 [] X Y T.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & A & _ & state & formed & built & _).
  destruct (@checked_call ds tr A names [] empty_context [] source (target one)
    formed state eq_refl I eq_refl eq_refl) as (inf & X & T & src & ty & _ & valid).
  destruct (valid 3 (make one) (proj2 (mixed_budget 3))) as (_ & Y & out & nf & eq).
  split; [exact inf|]. exists A,X,T,Y.
  exact (conj built (conj src (conj ty (conj out (conj nf eq))))).
Qed.

From Joint Require Import ExecutableIota.

(** Same admitted history. A successful recursor computation requires
    iota even though the source is readable and check_defeq accepts. *)
Definition active := call Direct [LZero]
  (ELam Singleton.ix BDefault prop (ELam major BDefault (EApp Singleton.B (EBVar 0)) truth))
  (ELam field BDefault prop point) bottom (EApp Singleton.C bottom).

Theorem iota_runs :
  gate names ds active = false /\ (exists X, read [] 0 active = Some X) /\
  check_defeq 6 ds [] empty_context active point = Accept tt /\
  whnf 4 ds [] empty_context active = Accept point.
Proof. split; [reflexivity|]. split; [eexists;reflexivity|]. split; reflexivity. Qed.

Lemma jump_unfold env ps e z : jump env ps e z -> core_unfold env ps e = Accept (Some z).
Proof.
  intros [n us xs b op]. destruct (raw_delta op) as (d & v & ok & clear_d & val & ->).
  unfold core_unfold. rewrite spine_apps,app_nil_r. cbn [core_spine]. rewrite ok.
  cbn [bind]. unfold transparent in clear_d.
  destruct (decl_kind_of d); try contradiction; now rewrite val.
Qed.

Lemma route_mixed env ps e y r : route env ps e y r -> VRTClosure (mixed env ps) e y.
Proof.
  induction 1 as [e n bi A b beta|e h z y r beta j _ _ ih].
  - exact (mixed_raw _ _ beta).
  - exact (VRTC_trans (mixed_raw _ _ beta) (VRTC_head (or_intror j) ih)).
Qed.

Theorem iota_required :
  ~VRTClosure (mixed ds []) active point /\
  (forall r, ~route ds [] active point r) /\ ~passive ds [] active.
Proof.
  assert (no : ~VRTClosure (mixed ds []) active point).
  { intro path. apply VRTC_to_hd in path. inversion path as [|e z y step rest]; subst.
    destruct step as [b|j].
    - exact (@settled_raw active I z b).
    - pose proof (jump_unfold j) as eq.
      change (Accept None = Accept (Some z)) in eq. discriminate. }
  split; [exact no|]. split; [intros r path; exact (no (route_mixed path))|].
  intro p. destruct BodyChecks.checked as (_ & _ & _ & tr & A & _ & state & formed & _).
  destruct iota_runs as (_ & [X rd] & _ & run).
  assert (s : slots empty_context 0) by (intros i impossible; inversion impossible).
  exact (no (proj1 (public_reflect formed state s p rd run))).
Qed.
Print Assumptions covered_lift.
Print Assumptions covered_subst.
Print Assumptions covered_raw.
Print Assumptions covered_levels.
Print Assumptions covered_apps.
Print Assumptions entry_ok.
Print Assumptions covered_jump.
Print Assumptions gate_passive.
Print Assumptions context_size.
Print Assumptions checked_call.
Print Assumptions mixed_budget.
Print Assumptions mixed_typed.
Print Assumptions iota_runs.
Print Assumptions jump_unfold.
Print Assumptions route_mixed.
Print Assumptions iota_required.
