(** A single declaration over any executable environment. The semantic
    environment F specifies what counts as a valid body at its header.
    No relationship between those environments is required for the
    common-bottom fragment. The assumption case ignores its body. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Reduction LabelledProgram BottomWorld BottomView
  PrefixMatchAlias.
From Joint Require DLeafDecide DLeafSimple AtomProof BottomProgram
  BottomCheck BottomEntry BottomAdmit.
From Live Require Twins.
From Canopy Require Cases Under Machine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition fresh env n:=name_mem n reserved_names=false /\ find_decl n env=None.
Definition batch f env n s t T:=
  check_declarations f env [BottomAdmit.input n s t T].
Definition body_ok F U t T:=VHasType F U [] (labelled B t) (A T).

Lemma one f env n s t T : batch f env n s t T=admit f env (BottomAdmit.input n s t T).
Proof.
  unfold batch. cbn [check_declarations].
  now destruct (admit f env (BottomAdmit.input n s t T)).
Qed.

Theorem sound F U f env n s t T out :
  VEnvWF F -> batch f env n s t T=Accept out ->
  fresh env n /\ (s=assumption \/ body_ok F U t T) /\
  BottomAdmit.cost s t T<=f /\ out=BottomAdmit.add env n s t T.
Proof.
  intros wf. rewrite one,BottomEntry.accepted.
  intros (free&absent&cases&bill&eq). split;[now split|].
  split;[|now split]. destruct cases as [ax|syn];[now left|].
  right. exact (@BottomProgram.sound F wf U [] t T (AtomProof.of_synth syn)).
Qed.

Theorem exact F U f env n s t T out : Cases.regime F false ->
  (batch f env n s t T=Accept out <->
   fresh env n /\ (s=assumption \/ body_ok F U t T) /\
   BottomAdmit.cost s t T<=f /\ out=BottomAdmit.add env n s t T).
Proof.
  intros [wf low]. rewrite one,BottomEntry.accepted.
  unfold fresh,body_ok.
  change (VHasType F U [] (labelled B t) (A T)) with
    (VHasType F U (telescope []) (labelled B t) (A T)).
  rewrite (@Under.accepted F wf low U [] t T). tauto.
Qed.

Theorem reader F U f env n s t T out ps : Cases.regime F false -> s<>assumption ->
  (batch f env n s t T=Accept out <->
   fresh env n /\ Machine.reads_at F U ps [] t T /\
   BottomAdmit.budget s t T<=f /\ out=BottomAdmit.add env n s t T).
Proof.
  intros low val. rewrite (@exact F U f env n s t T out low),(@Machine.reader F false low U ps [] t T).
  unfold body_ok. change (telescope []) with (@nil VExpr).
  destruct s;cbn [BottomAdmit.cost];tauto.
Qed.

Definition loop:=label (fun _:unit=>leaf 0) omega.
Definition target:=leaf 0.

Lemma loop_bill s : s<>assumption -> BottomAdmit.cost s loop target=5.
Proof. destruct s;[contradiction| | |];reflexivity. Qed.

Theorem rejection env n s f : fresh env n -> s<>assumption ->
  batch f env n s loop target=
    if 5<=?f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  intros [free absent] val. rewrite one. unfold BottomAdmit.input.
  rewrite (@BottomEntry.value env n s loop target f free val),absent.
  change (Syntax.scoped 0 (body loop)) with true.
  change empty_context with (ctx []).
  rewrite BottomCheck.public.
  destruct s;[contradiction| | |];destruct f as [|[|[|[|[|f]]]]];reflexivity.
Qed.

Theorem gap F U high env n s : Cases.regime F high -> fresh env n -> s<>assumption ->
  (high=true <-> exists t T,body_ok F U t T /\
    forall f out,batch f env n s t T<>Accept out).
Proof.
  intros regime clean val. destruct high.
  - split;[|reflexivity]. intros _.
    exists loop,target. split.
    + exact (@Cases.all F true regime U [] loop target eq_refl ltac:(cbn;lia)).
    + intros f out. rewrite (@rejection env n s f clean val). destruct (5<=?f);discriminate.
  - split;[discriminate|]. intros (t&T&valid&never).
    exfalso. apply (never (BottomAdmit.cost s t T) (BottomAdmit.add env n s t T)).
    apply (proj2 (@exact F U _ env n s t T _ regime)).
    exact (conj clean (conj (or_intror valid) (conj (le_n _) eq_refl))).
Qed.

(** Direct evaluation of all four input styles at the rejection threshold. *)
Theorem concrete :
  batch 5 [] Twins.z (definition HintOpaque) loop target=Reject TypeMismatch /\
  batch 5 [] Twins.z opaque loop target=Reject TypeMismatch /\
  batch 5 [] Twins.z theorem loop target=Reject TypeMismatch /\
  batch 5 [] Twins.z assumption loop target=Accept (BottomAdmit.add [] Twins.z assumption loop target).
Proof. vm_compute. repeat split. Qed.

Print Assumptions one.
Print Assumptions sound.
Print Assumptions exact.
Print Assumptions reader.
Print Assumptions loop_bill.
Print Assumptions rejection.
Print Assumptions gap.
Print Assumptions concrete.
