(** Every inhabited function domain in an assumption telescope
    produces a final charge of two. Charge three requires that the
    function occupy the parameter slot at index zero. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView DLeafAlgebra Injectivity.
From Joint Require BottomCheck BottomCost BottomNormal BottomProgram BottomRawInfer DLeafSimple
  DLeafDecide DLeafMachine AtomProof.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require GraphResult Diagonal.
From Least Require NoArgument Inhabit Open Compute.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Local Abbreviation derives := (typed (DLeafSimple.compatible bit)).
Definition eligible G i :=
  exists a b,nth_error G i=Some (arr a b) /\
    (Forall NoArgument.valid G -> NoArgument.valid a).

Definition fits G k d :=
  exists t u,derives G t u /\ Compute.depth G t=k /\ Compute.need G t=k+d.

Lemma applied G i : eligible G i <-> exists x u,derives G (app (var i) x) u.
Proof.
  split.
  - intros (a&b&slot&ok). exists (Inhabit.choose G a),b.
    apply elimT with a;[now constructor|now apply Inhabit.complete].
  - intros (x&u&ty). apply DLeafDecide.computes in ty.
    cbn [DLeafDecide.synth] in ty.
    destruct (nth_error G i) as [[j|a b]|] eqn:slot;try discriminate.
    cbn [option_map DLeafSimple.classify] in ty.
    destruct (DLeafDecide.synth bit G x) as [k|] eqn:arg;[|discriminate].
    destruct (DLeafDecide.eq_formula _ _) as [<-|];[|discriminate].
    exists a,b. split;[exact slot|]. apply Inhabit.exact.
    exists x. now apply AtomProof.of_synth.
Qed.

Lemma arguments G t u i x xs : derives G t u ->
  core_spine (body t) []=(EBVar i,x::xs) -> eligible G i.
Proof.
  induction t as [j|a v ih|t ih v _] in u,x,xs|-*;intros ty hit;try discriminate.
  apply DLeafDecide.computes in ty. cbn [DLeafDecide.synth] in ty.
  destruct (DLeafDecide.synth bit G t) as [[p|q|d c]|] eqn:h;try discriminate.
  destruct (@DLeafDecide.witness bit G t _ h) as (r&fn&_).
  change (core_spine (body t) [body v]=(EBVar i,x::xs)) in hit.
  destruct (@ArrowMachine.shape bottom t (length G) (DLeafMachine.scope fn) [])
    as [(j&args&ok&s)|(n&bi&A&b&args&s)].
  - assert (step:core_spine (body t) [body v]=(EBVar j,args++[body v])).
    { pose proof (Batch.rebuild (body t) []) as back. change (core_spine (body t) []=(EBVar j,args)) in s.
      rewrite s in back. change (core_apps (EBVar j) args=body t) in back.
      rewrite <-back,Batch.spine. reflexivity. }
    rewrite step in hit. injection hit as -> _.
    destruct args as [|w ws].
    + pose proof (Batch.rebuild (body t) []) as back.
      change (core_spine (body t) []=(EBVar i,[])) in s. rewrite s in back.
      change (EBVar i=body t) in back.
      assert (t=var i) by (destruct t;try discriminate;now injection back as ->).
      subst t. apply applied. exists v,u. apply AtomProof.of_synth.
      cbn [DLeafDecide.synth] in h|-*. now rewrite h.
    + exact (ih r w ws fn s).
  - pose proof (Batch.rebuild (body t) []) as back.
    change (core_spine (body t) []=(ELam n bi A b,args)) in s. rewrite s in back.
    change (core_apps (ELam n bi A b) args=body t) in back.
    rewrite <-back,Batch.spine in hit. discriminate.
Qed.

Lemma tail g k e : program g e -> program g (Open.tail k e).
Proof.
  induction k as [|k ih] in e|-*;intro pg.
  - now rewrite (@Open.zero _ _ pg).
  - destruct (Batch.next e) as [v|] eqn:next.
    + rewrite (@Open.step_tail k _ _ next). exact (ih v (proj1 (@Open.advance _ _ _ pg next))).
    + unfold Open.tail. rewrite (@Open.still _ _ next). change (program g (Open.tail 0 e)). now rewrite (@Open.zero g e pg).
Qed.

Lemma typed_output G t u k : derives G t u -> Open.least k (body t) ->
  exists v,Open.result k (body t)=body v /\ derives G v u.
Proof.
  intros ty first.
  assert (pg:program (ctx G) (body t)).
  { exists (length G),bottom,t. exact (conj (@GraphResult.bindings G) (conj (DLeafMachine.scope ty) eq_refl)). }
  pose proof (@Open.exact _ _ _ pg first [] [] (Open.cost k (body t)) (BottomRawInfer.support _ _)) as run.
  rewrite Nat.leb_refl in run.
  pose proof (@BottomProgram.sound _ VEnvWF_empty 0 G t u ty) as start.
  destruct (@BottomNormal.preserves _ VEnvWF_empty empty_injectivity 0 G t [] [] (ctx G)
    _ _ (@GraphResult.bindings G) (ex_intro _ _ start) run) as (v&eq&_&syn&_).
  exists v. split;[exact eq|]. apply AtomProof.of_synth.
  now rewrite <-syn,(DLeafDecide.computes ty).
Qed.

Lemma endpoint g G e : program g e -> Batch.next e=None ->
  (forall i x xs,core_spine (Open.finish e) []=(EBVar i,x::xs) -> eligible G i) ->
  Open.fee e=1 \/ (Open.fee e=2 /\ exists i,eligible G i) \/ (Open.fee e=3 /\ eligible G 0).
Proof.
  intros (d&p&[i|a t|t u]&sg&sc&->) no infer;try now left.
  set (e:=emit p (app t u)) in *.
  destruct (@ArrowMachine.shape p (app t u) d sc [])
    as [(j&args&ok&s)|(n&bi&A&b&args&s)].
  - pose proof (Batch.rebuild e []) as back. change (core_spine e []=(EBVar j,args)) in s.
    rewrite s in back. destruct args as [|v vs];[discriminate|].
    right. left. split.
    + change (match fst (core_spine e []) with ELam _ _ _ _=>3 | _=>2 end=2).
      now rewrite s.
    + exists j. apply (infer j v vs). unfold Open.finish. now rewrite s.
  - pose proof (Batch.rebuild e []) as back. change (core_spine e []=(ELam n bi A b,args)) in s.
    rewrite s in back. destruct args as [|v vs];[discriminate|].
    right. right. split.
    + change (match fst (core_spine e []) with ELam _ _ _ _=>3 | _=>2 end=3).
      now rewrite s.
    + change (match core_spine e [] with
        | (ELam n bi A b,x::xs)=>if Batch.guarded b xs 1 then Some (core_beta (ELam n bi A b) (x::xs)) else None
        | _=>None end=None) in no.
      rewrite s in no. destruct (Batch.guarded b vs 1) eqn:guard;[discriminate|].
      destruct (@Open.rejected (ELam n bi A b) (v::vs) [] guard) as (x&xs&eq).
      apply (infer 0 x xs). unfold Open.finish. rewrite s. unfold core_beta.
      now rewrite eq,Batch.spine,app_nil_r.
Qed.

Lemma necessary G k d : fits G k d ->
  d=1 \/ (d=2 /\ exists i,eligible G i) \/ (d=3 /\ eligible G 0).
Proof.
  intros (t&u&ty&depth&fuel).
  pose proof (proj2 (Compute.minimal ty bottom)) as first.
  change (Open.least (Compute.depth G t) (body t)) in first.
  change (Compute.depth G t+Open.fee (Open.tail (Compute.depth G t) (body t))=k+d) in fuel.
  rewrite depth in fuel,first. apply Nat.add_cancel_l in fuel. rewrite <-fuel.
  destruct (@typed_output G t u k ty first) as (v&eq&out).
  destruct (Open.somewhere bottom t) as (g&pg).
  apply (@endpoint g G _ (@tail g k _ pg)).
  - exact (proj1 (@Open.station g k _ pg) (proj1 first)).
  - intros i x xs hit. apply (@arguments G v u i x xs out). now rewrite <-eq.
Qed.

Lemma supply G t u k d : derives G t u -> Open.least k (body t) ->
  Open.fee (Open.tail k (body t))=d -> fits G k d.
Proof.
  intros ty first price. exists t,u. split;[assumption|].
  assert (depth:Compute.depth G t=k) by exact (Compute.unique (proj2 (Compute.minimal ty bottom)) first).
  split;[exact depth|].
  change (Compute.depth G t+Open.fee (Open.tail (Compute.depth G t) (body t))=k+d).
  now rewrite depth,price.
Qed.

Lemma at_zero G t u d : derives G t u -> Batch.next (body t)=None ->
  Open.fee (body t)=d -> fits G 0 d.
Proof.
  intros ty no price. apply (@supply G t u 0 d ty).
  - split;[intros m _;now apply Open.still|intros;lia].
  - destruct (Open.somewhere bottom t) as (g&pg).
    change (program g (body t)) in pg. now rewrite (@Open.zero g _ pg).
Qed.

Lemma pad G k d : fits G k d -> fits G (S k) d.
Proof.
  intros (t&u&ty&depth&fuel). set (s:=app (lam u (var 0)) t).
  assert (wrap:derives G s u).
  { apply elimT with u;[constructor;constructor;reflexivity|exact ty]. }
  assert (next:Batch.next (body s)=Some (body t)) by reflexivity.
  apply (@supply G s u (S k) d wrap).
  - destruct (Open.somewhere bottom s) as (g&pg).
    apply (proj2 (@Open.shift_least g k _ _ pg next)).
    rewrite <-depth. exact (proj2 (Compute.minimal ty bottom)).
  - rewrite (@Open.step_tail k _ _ next).
    change (Compute.depth G t+Open.fee (Open.tail (Compute.depth G t) (body t))=k+d) in fuel.
    rewrite depth in fuel. now apply Nat.add_cancel_l in fuel.
Qed.

Lemma base G d :
  d=1 \/ (d=2 /\ exists i,eligible G i) \/ (d=3 /\ eligible G 0) -> fits G 0 d.
Proof.
  intros [->|[[-> [i ok]]|[-> (a&b&slot&possible)]]].
  - apply (@at_zero G (lam (leaf 0) (var 0)) (arr (leaf 0) (leaf 0)) 1);
      [constructor;constructor| |];reflexivity.
  - destruct (proj1 (@applied G i) ok) as (x&u&ty).
    apply (@at_zero G (app (var i) x) u 2 ty);reflexivity.
  - set (x:=Inhabit.choose G a).
    assert (arg:derives G x a) by now apply Inhabit.complete.
    apply (@at_zero G (app (app (lam a (var 1)) x) x) b 3);try reflexivity.
    apply elimT with a;[|exact arg]. apply elimT with a;[|exact arg].
    constructor. constructor. exact slot.
Qed.

Theorem spectrum G k d : fits G k d <->
  d=1 \/ (d=2 /\ exists i,eligible G i) \/ (d=3 /\ eligible G 0).
Proof.
  split;[apply necessary|]. intro ok. induction k as [|k ih];[apply base|apply pad];assumption.
Qed.

Definition callable G r :=
  match r with
  | leaf _=>false
  | arr a _=>match Inhabit.available G with None=>Inhabit.truth a | Some _=>true end
  end.

Lemma domain G a b : callable G (arr a b)=true <->
  (Forall NoArgument.valid G -> NoArgument.valid a).
Proof.
  unfold callable. destruct (Inhabit.available G) as [[i r]|] eqn:test.
  - split;[|reflexivity]. intros _ all.
    destruct (@Inhabit.found G i r test) as [slot no].
    rewrite Forall_forall in all. specialize (all r (nth_error_In G i slot)).
    rewrite <-Inhabit.semantic in all. congruence.
  - rewrite Inhabit.semantic. split;[auto|intro h;apply h]. now apply Inhabit.missing.
Qed.

Definition first G:=match G with []=>false | r::_=>callable G r end.

Lemma head G : first G=true <-> eligible G 0.
Proof.
  unfold first,eligible. destruct G as [|[j|a b] G];cbn [nth_error].
  - split;[discriminate|intros (x&y&eq&_);discriminate].
  - split;[discriminate|intros (x&y&eq&_);discriminate].
  - rewrite domain. split.
    + intro ok. now exists a,b.
    + intros (x&y&eq&ok). now injection eq as -> ->.
Qed.

Lemma any G : existsb (callable G) G=true <-> exists i,eligible G i.
Proof.
  rewrite existsb_exists. split.
  - intros ([j|a b]&inside&ok);[discriminate|].
    destruct (In_nth_error G _ inside) as [i eq].
    exists i,a,b. split;[exact eq|]. now apply (@domain G a b).
  - intros (i&a&b&slot&ok). exists (arr a b).
    split;[now apply nth_error_In with i|now apply domain].
Qed.

Definition ceiling G:=if first G then 3 else if existsb (callable G) G then 2 else 1.

Theorem interval G k d : fits G k d <-> 1<=d<=ceiling G.
Proof.
  rewrite spectrum,<-any,<-head. unfold ceiling.
  assert (one:first G=true -> existsb (callable G) G=true).
  { rewrite head,any. intro ok. now exists 0. }
  destruct (first G),(existsb (callable G) G);intuition (try discriminate;try lia).
Qed.

Theorem single a b : ceiling [arr a b]=if Inhabit.truth a then 3 else 1.
Proof. unfold ceiling,first. cbn [existsb callable Inhabit.available Inhabit.truth]. now destruct (Inhabit.truth a),(Inhabit.truth b). Qed.

(** Moving one assumption can change the maximum final charge while
    preserving the set of available argument types. *)
Theorem order a b : ceiling [arr a b;a]=3 /\ ceiling [a;arr a b]>=2.
Proof.
  assert (right:eligible [arr a b;a] 0).
  { exists a,b. split;[reflexivity|]. intros all. exact (Forall_inv (Forall_inv_tail all)). }
  assert (left:eligible [a;arr a b] 1).
  { exists a,b. split;[reflexivity|]. intros all. exact (Forall_inv all). }
  unfold ceiling. rewrite (proj2 (head _) right).
  rewrite (proj2 (any [a;arr a b]) (ex_intro _ 1 left)).
  destruct (first [a;arr a b]);lia.
Qed.

Example sharp i :
  let a:=leaf i in
    ceiling [arr a a]=1 /\ ceiling [a;arr a a]=2 /\ ceiling [arr a a;a]=3.
Proof. repeat split. Qed.

(** In the executable formulation the surrounding telescope contains only
    assumption slots. The checker fuel is existential and may depend on
    the witness. WHNF is tested at every fuel. *)
Definition realized env G k d :=
  exists t u f y,
    check f env [] (ctx G) (body t) (paint u)=Accept tt /\
    Open.least k (body t) /\
    forall n,whnf n env [] (ctx G) (body t)=
      if k+d<=?n then Accept y else Decline OutOfFuel.

Lemma threshold p q (x y:expr) :
  (forall f,(if p<=?f then Accept x else Decline OutOfFuel)=
            (if q<=?f then Accept y else Decline OutOfFuel)) -> p=q.
Proof.
  intro all. pose proof (all p) as left. pose proof (all q) as right.
  rewrite Nat.leb_refl in left,right.
  destruct (Nat.leb_spec p q),(Nat.leb_spec q p);try discriminate;lia.
Qed.

Theorem public env G k d : realized env G k d <-> 1<=d<=ceiling G.
Proof.
  rewrite <-interval. split.
  - intros (t&u&f&y&accepted&small&runs).
    apply BottomCheck.accepted in accepted as [_ typed].
    pose proof (AtomProof.of_synth typed) as ty.
    exists t,u. split;[exact ty|]. split.
    + exact (Compute.unique (proj2 (Compute.minimal ty bottom)) small).
    + apply (@threshold _ _ (Compute.output G t) y). intro n.
      rewrite <-(@Compute.exact G t u ty env [] (ctx G) n (@GraphResult.bindings G)).
      apply runs.
  - intros (t&u&ty&depth&fuel).
    exists t,u,(BottomCheck.price (BottomCost.analyze G t) u),(Compute.output G t).
    split.
    + apply BottomCheck.accepted. split;[lia|]. now apply DLeafDecide.computes.
    + split.
      * rewrite <-depth. exact (proj2 (Compute.minimal ty bottom)).
      * intro n. now rewrite (@Compute.exact G t u ty env [] (ctx G) n (@GraphResult.bindings G)),fuel.
Qed.

Print Assumptions applied.
Print Assumptions arguments.
Print Assumptions tail.
Print Assumptions typed_output.
Print Assumptions endpoint.
Print Assumptions necessary.
Print Assumptions supply.
Print Assumptions at_zero.
Print Assumptions pad.
Print Assumptions base.
Print Assumptions spectrum.
Print Assumptions domain.
Print Assumptions head.
Print Assumptions any.
Print Assumptions interval.
Print Assumptions single.
Print Assumptions order.
Print Assumptions sharp.
Print Assumptions threshold.
Print Assumptions public.
