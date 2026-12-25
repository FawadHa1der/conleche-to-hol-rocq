(** A complete decision for the one-parameter, one-row probe.
    It also applies when the fixed second row forwards the input. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchAlias PrefixMatchBridge SeedTower.
From Joint Require DLeafSimple DLeafMachine BottomProgram BottomNormal Reopen BottomRawInfer.
From Bridge Require Observe.
From Live Require Probe Twins.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require Rewrite Semantics Diagonal GraphResult.
From Least Require Model Open Compute Domain Install NoArgumentAll Inhabit.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition pass:=Probe.Known Observe.Pass.
Definition show y :=
  match y with
  | EBVar 0=>Some pass
  | ELam _ _ _ _=>Some (Probe.Pause true y [])
  | _=>None
  end.

Definition one a u t k:=Semantics.probe (Rewrite.uniform k) (Domain.rows a u t) [Twins.z].
Definition two u t k:=Semantics.probe (Rewrite.uniform k) (Install.rows u t) [Twins.c].

Lemma pure k t : exists v, Open.tail k (body t)=body v.
Proof.
  induction k as [|k ih] in t|-*.
  - exists t. now destruct t.
  - destruct (Batch.next (body t)) as [x|] eqn:hit.
    + destruct (@Open.moves bottom t x hit) as (u&step&more).
      destruct (proj1 (@raw_image bottom t x) (VRTC_head step more)) as (v&_&eq).
      rewrite (@Open.step_tail k _ _ hit),eq. apply ih.
    + exists t. unfold Open.tail. rewrite (@Open.still _ _ hit). now destruct t.
Qed.

Lemma read_one a u t k : one a u t k=show (Open.tail k (body t)).
Proof.
  destruct (pure k t) as (v&eq).
  change (Probe.run [entry exposed Twins.z [] (paint (arr a u))
    (ELam NameAnon BDefault (paint a) (Open.tail k (body t)))] [Twins.z]=show (Open.tail k (body t))).
  rewrite eq. destruct v as [[|i]|b w|[i|b w|f x] y];reflexivity.
Qed.

Lemma read_two u t k : two u t k=show (Open.tail k (body t)).
Proof.
  destruct (pure k t) as (v&eq).
  assert (guide:Rewrite.guide (Rewrite.uniform k) (Install.rows u t)=
    [entry exposed Twins.c [] (Install.signature u) Twins.link;
     entry exposed Twins.z [] (Install.signature u) (Twins.lam (Open.tail k (body t)))])
    by now destruct k.
  change (Probe.run (Rewrite.guide (Rewrite.uniform k) (Install.rows u t)) [Twins.c]=show (Open.tail k (body t))).
  rewrite guide,eq. destruct v as [[|i]|b w|[i|b w|f x] y];reflexivity.
Qed.

Lemma same t : Batch.next (body t)=None -> show (body t)=show (Open.finish (body t)).
Proof.
  destruct t as [i|a t|f x];try reflexivity.
  set (e:=EApp (body f) (body x)).
  change (match core_spine e [] with
    | (ELam n bi A b,a::xs)=>if Batch.guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
    | _=>None end=None -> None=show (Open.finish e)).
  unfold Open.finish. destruct (core_spine e []) as [h xs].
  destruct h;try reflexivity. destruct xs as [|y ys];[reflexivity|].
  destruct (Batch.guarded h2 ys 1) eqn:g;[discriminate|].
  destruct (@Open.rejected (ELam n b h1 h2) (y::ys) [] g) as (w&ws&eq).
  unfold core_beta. rewrite eq. destruct (Batch.nonempty (EBVar 0) w ws) as (l&r&->). reflexivity.
Qed.

Definition forecast G t k:=
  if Compute.depth G t<=?k then show (Compute.output G t) else None.

Theorem exact G t u k : typed (DLeafSimple.compatible bit) G t u ->
  show (Open.tail k (body t))=forecast G t k.
Proof.
  intro ty. pose proof (DLeafMachine.scope ty) as sc.
  assert (pg:program (ctx G) (body t)) by (exists (length G),bottom,t;exact
    (conj (@GraphResult.bindings G) (conj sc eq_refl))).
  pose proof (proj2 (Compute.minimal ty bottom)) as low.
  change (Open.least (Compute.depth G t) (body t)) in low.
  unfold forecast. destruct (Nat.leb_spec (Compute.depth G t) k) as [le|lt].
  - change (show (Open.tail k (body t))=show (Open.finish (Open.tail (Compute.depth G t) (body t)))).
    unfold Open.tail at 1. rewrite (proj1 low k le).
    pose proof (proj1 (@Open.station _ _ _ pg) (proj1 low)) as endp.
    unfold Open.stopped in endp. fold (Open.tail (Compute.depth G t) (body t)).
    destruct (pure (Compute.depth G t) t) as (v&eq). rewrite eq in endp|-*. now apply same.
  - assert (go:~Open.stopped k (body t)).
    { intro h. pose proof (proj2 low k (proj2 (@Open.station _ _ _ pg) h)). lia. }
    unfold Open.stopped in go. destruct (pure k t) as (v&eq). rewrite eq in go|-*.
    destruct v;[contradiction|contradiction|reflexivity].
Qed.

Definition safe a:=
  match a with leaf _=>true | arr b _=>negb (Inhabit.truth b) end.

Lemma normal G t u : typed (DLeafSimple.compatible bit) G t u ->
  exists v, Compute.output G t=body v /\ typed (DLeafSimple.compatible bit) G v u /\
    forall z,~wh_step (forget v) z.
Proof.
  intro ty. pose proof (@Compute.exact G t u ty [] [] _ (Compute.need G t)
    (@GraphResult.bindings G)) as run. rewrite Nat.leb_refl in run.
  pose proof (VEnvDeclsWF_to_VEnvWF (history start)) as wf.
  pose proof (@BottomProgram.sound _ wf 0 G _ _ ty) as begin.
  destruct (@BottomNormal.preserves _ wf (PrefixMatchBridge.safe start) 0 G t [] [] (ctx G)
    (Compute.need G t) (Compute.output G t) (@GraphResult.bindings G) (ex_intro _ _ begin) run)
    as (v&eq&_&_&pres&_).
  pose proof (VIsDefEq_refl_r (pres _ begin)) as endp.
  exists v. split;[exact eq|]. split.
  - exact (proj1 (@BottomProgram.exact_type _ wf (PrefixMatchBridge.safe start) 0 G v u) endp).
  - apply (proj1 (raw_normal bottom v)).
    rewrite <-eq. exact (proj2 (proj1 (@public_result [] [] _ (body t) (Compute.output G t)
      (ex_intro _ (length G) (ex_intro _ bottom (ex_intro _ t (conj (@GraphResult.bindings G)
       (conj (DLeafMachine.scope ty) eq_refl))))) (BottomRawInfer.support _ _)) (ex_intro _ _ run))).
Qed.

Theorem decisive a t u : safe a=true -> typed (DLeafSimple.compatible bit) [a] t u ->
  exists o,show (Compute.output [a] t)=Some o.
Proof.
  intros ok ty. destruct (normal ty) as (v&eq&tv&stop).
  assert (shape:v=var 0 \/ exists b w,v=lam b w).
  { destruct a as [i|d c];[exact (@NoArgumentAll.atom u i v tv stop)|].
    apply (@NoArgumentAll.general u d c v);try assumption.
    intro yes. unfold safe in ok. rewrite (proj2 (Inhabit.semantic d) yes) in ok. discriminate. }
  rewrite eq. destruct shape as [->|(b&w&->)];eexists;reflexivity.
Qed.

Theorem least a u t f : safe a=true ->
  check_declarations f [] (Domain.inputs a u t)=Accept (Domain.rows a u t) ->
  forall k,(exists o,one a u t k=Some o) <-> Compute.depth [a] t<=k.
Proof.
  rewrite Domain.admitted. intros ok [_ ty] k. rewrite read_one,(exact k ty).
  destruct (decisive ok ty) as [o eq]. unfold forecast. rewrite eq.
  destruct (Nat.leb_spec (Compute.depth [a] t) k);split;try lia;[intro;now exists o|intros [y bad];discriminate].
Qed.

Definition complete a :=
  forall u t f, check_declarations f [] (Domain.inputs a u t)=Accept (Domain.rows a u t) ->
    exists k o, one a u t k=Some o.

Theorem obstruction a : safe a=false ->
  exists u t f,check_declarations f [] (Domain.inputs a u t)=Accept (Domain.rows a u t) /\
    forall k,one a u t k=None.
Proof.
  destruct a as [i|b c];[discriminate|]. intro h. cbn [safe] in h.
  apply negb_false_iff in h. set (x:=Inhabit.witness b).
  exists c,(app (var 0) x),(Domain.bill (arr b c) c (app (var 0) x)).
  split.
  - apply Domain.admitted. split;[lia|]. eapply elimT with (A:=b).
    + apply Arrows.lookup. reflexivity.
    + exact (@Inhabit.inhabit b [arr b c] h).
  - intro k. rewrite read_one. now destruct k.
Qed.

Theorem spectrum a : complete a <-> safe a=true.
Proof.
  split.
  - intro all. destruct (safe a) eqn:ok;[reflexivity|].
    destruct (@obstruction a ok) as (u&t&f&accepted&blind).
    destruct (all _ _ _ accepted) as (k&o&eq). rewrite blind in eq. discriminate.
  - intros ok u t f accepted. exists (Compute.depth [a] t).
    apply (@least a u t f ok accepted). lia.
Qed.

Lemma returned y : show y=Some pass <-> y=EBVar 0.
Proof. destruct y;try (split;discriminate). destruct n;split;try reflexivity;discriminate. Qed.

Theorem reflects a u t f colour : safe a=true ->
  check_declarations f [] (Domain.inputs a u t)=Accept (Domain.rows a u t) ->
  (forall p,forget (colour p)=p) ->
  (Observe.reflects (Domain.rows a u t) [Twins.z] colour <->
    Compute.output [a] t=EBVar 0).
Proof.
  intros ok run erase. destruct (proj1 (Domain.admitted a u t f) run) as [_ ty].
  destruct (decisive ok ty) as [o eq].
  assert (hit:one a u t (Compute.depth [a] t)=Some o).
  { rewrite read_one,(exact _ ty). unfold forecast. now rewrite Nat.leb_refl. }
  rewrite (proj1 (@Semantics.admitted f _ _ _ _ o colour run erase hit)),<-returned,eq.
  unfold pass. split;congruence.
Qed.

Theorem admitted u t f : Install.executes u t f ->
  forall k,(exists o,two u t k=Some o) <-> Compute.depth [Twins.b] t<=k.
Proof.
  rewrite Install.general. intros [_ ty] k. rewrite read_two,<- (read_one Twins.b u).
  apply (@least Twins.b u t (Domain.bill Twins.b u t));[reflexivity|].
  apply Domain.admitted. split;[lia|assumption].
Qed.

Print Assumptions pure.
Print Assumptions read_one.
Print Assumptions read_two.
Print Assumptions same.
Print Assumptions exact.
Print Assumptions normal.
Print Assumptions decisive.
Print Assumptions least.
Print Assumptions obstruction.
Print Assumptions spectrum.
Print Assumptions returned.
Print Assumptions reflects.
Print Assumptions admitted.
