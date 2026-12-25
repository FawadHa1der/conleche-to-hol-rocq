(** Public checking of the two-row experiment, with an arbitrary
    codomain. The first theorem allows the program to use its outer
    argument. In the closed case we can remove that assumption from
    the typing context, while retaining the exact fuel threshold. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias SeedTower AtomCost.
From Joint Require AfterRun BottomEntry BottomAdmit BottomCheck BottomCost BottomInfer
  BottomCompare HorizonAdmit SpineInfer DLeafSimple DLeafDecide AtomProof.
From Front Require Import HeadStep.
From Live Require Twins.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition signature (u:Arrows.tree):=paint (arr Twins.b u).
Definition first u t:=entry exposed Twins.z [] (signature u) (Twins.lam (body t)).
Definition rows u t:=[entry exposed Twins.c [] (signature u) Twins.link; first u t].
Definition inputs u t:=[submit exposed Twins.z [] (signature u) (Twins.lam (body t));
                        submit exposed Twins.c [] (signature u) Twins.link].
Definition query:=call Twins.c (body (ident Twins.a)).
Definition executes u t f:=exists e,check_declarations f [] (inputs u t)=Accept e /\
    check f e [] empty_context query (paint u)=Accept tt.

Definition head_price u t:=
  BottomAdmit.budget exposed (Arrows.lam Twins.b t) (arr Twins.b u).
Definition link_sample u :=
  bind_cost Twins.b (SpineInfer.cost [SpineInfer.link Twins.z Twins.b u] [Twins.b] (var 0)).
Definition link_price u:=BottomCheck.price (link_sample u) (arr Twins.b u).
Definition query_price u:=BottomCheck.price
    (SpineInfer.cost [SpineInfer.link Twins.c Twins.b u] [] (ident Twins.a)) u.
Definition total u t:=Nat.max (head_price u t) (link_price u).
Definition charge u t:=Nat.max (total u t) (query_price u).

Lemma inside u t :
  DLeafDecide.synth bit [] (Arrows.lam Twins.b t)=Some (DLeafSimple.classify bit (arr Twins.b u)) <->
  typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof.
  cbn [DLeafDecide.synth DLeafSimple.classify].
  split.
  - destruct (DLeafDecide.synth bit [Twins.b] t) as [r|] eqn:ok;[|discriminate].
    intro eq. injection eq as ->. exact (AtomProof.of_synth ok).
  - intros ty. now rewrite (DLeafDecide.computes ty).
Qed.

Lemma program u t f out :
  admit f [] (submit exposed Twins.z [] (signature u) (Twins.lam (body t)))=Accept out <->
  head_price u t<=f /\ typed (DLeafSimple.compatible bit) [Twins.b] t u /\ out=[first u t].
Proof.
  unfold Twins.lam. rewrite <-BottomView.lambda. unfold signature.
  rewrite BottomEntry.value_ok,inside by discriminate || reflexivity.
  unfold head_price,BottomAdmit.add,first,Twins.lam,signature. rewrite BottomView.lambda.
  tauto.
Qed.

Lemma link_step u t n :
  BottomInfer.step [first u t] n empty_context Twins.link =
    BottomCost.answer n (link_sample u).
Proof.
  unfold Twins.link,Twins.lam,link_sample. apply BottomInfer.binding.
  apply (@SpineInfer.step [first u t] [SpineInfer.link Twins.z Twins.b u] [Twins.b] (var 0) n).
  constructor;[exists exposed,(Twins.lam (body t));reflexivity|constructor].
Qed.

Lemma link_result u : snd (link_sample u)=returns (arr Twins.b u).
Proof. reflexivity. Qed.

Lemma two u : 2<=link_price u.
Proof. unfold link_price,BottomCheck.price. lia. Qed.

Lemma link_check u t f :
  check f [first u t] [] empty_context Twins.link (signature u)=
    if link_price u<=?f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check,signature. rewrite BottomCheck.sort.
  pose proof (two u).
  destruct f as [|n].
  - destruct (Nat.leb_spec (link_price u) 0);[lia|reflexivity].
  - change (infer (S n) [first u t] [] empty_context Twins.link) with
      (BottomInfer.step [first u t] n empty_context Twins.link).
    rewrite link_step. unfold BottomCost.answer. rewrite link_result.
    unfold link_price,BottomCheck.price in *. rewrite link_result in *.
    destruct (Nat.leb_spec 2 (S n)),(Nat.leb_spec (fst (link_sample u)) n),
      (Nat.leb_spec (Nat.max (S (fst (link_sample u)))
        (Nat.max 2 (BottomCompare.bill (arr Twins.b u) (arr Twins.b u)))) (S n));
      try lia;try reflexivity;cbn [Syntax.bind BottomCost.outcome];rewrite BottomCheck.conversion;
      rewrite (proj2 (BottomCompare.agrees _ _) eq_refl);
      destruct (Nat.leb_spec (BottomCompare.bill (arr Twins.b u) (arr Twins.b u)) (S n));try lia;reflexivity.
Qed.

Lemma forward u t f :
  admit f [first u t] (submit exposed Twins.c [] (signature u) Twins.link) =
    if link_price u<=?f then Accept (rows u t) else Decline OutOfFuel.
Proof.
  unfold submit,exposed,admit,checked_constant.
  unfold signature. rewrite BottomEntry.head,HorizonAdmit.ordinary by reflexivity.
  change (find_decl Twins.c [first u t]) with (@None declaration).
  destruct (Nat.leb_spec 2 f) as [ok|late].
  - cbn [Syntax.bind]. fold (signature u).
    rewrite link_check. now destruct (link_price u<=?f).
  - pose proof (two u). destruct (Nat.leb_spec (link_price u) f);[lia|reflexivity].
Qed.

Theorem public u t f out :
  check_declarations f [] (inputs u t)=Accept out <->
  total u t<=f /\ typed (DLeafSimple.compatible bit) [Twins.b] t u /\ out=rows u t.
Proof.
  change (check_declarations f [] ([submit exposed Twins.z [] (signature u) (Twins.lam (body t))]++
    [submit exposed Twins.c [] (signature u) Twins.link])=Accept out <-> total u t<=f /\ typed (DLeafSimple.compatible bit) [Twins.b] t u /\ out=rows u t).
  rewrite AfterRun.snoc. unfold total. rewrite Nat.max_lub_iff.
  split.
  - intros (mid & run & step).
    apply (@AfterRun.snoc f [] [] _ mid) in run as (e & start & ins).
    injection start as <-. apply program in ins as (le & ty & ->).
    rewrite forward in step. destruct (Nat.leb_spec (link_price u) f);[|discriminate].
    injection step as <-. tauto.
  - intros [[le free] [ty ->]]. exists [first u t]. split.
    + apply (@AfterRun.snoc f [] [] _ _). exists []. split;[reflexivity|].
      apply program. auto.
    + rewrite forward,(proj2 (Nat.leb_le _ _) free). reflexivity.
Qed.

Theorem checking u t f :
  check f (rows u t) [] empty_context query (paint u)=Accept tt <-> query_price u<=f.
Proof.
  assert (hit:Forall (SpineInfer.found (rows u t)) [SpineInfer.link Twins.c Twins.b u]).
  { constructor;[exists exposed,Twins.link;reflexivity|constructor]. }
  unfold query. change (check f (rows u t) [] (ctx [])
    (SpineInfer.term [SpineInfer.link Twins.c Twins.b u] (ident Twins.a)) (paint u)=Accept tt <-> query_price u<=f).
  rewrite SpineInfer.checking by exact hit. fold (query_price u).
  destruct (Nat.leb_spec (query_price u) f);[|split;[discriminate|lia]].
  change (require (BottomCompare.same u u) TypeMismatch=Accept tt <-> query_price u<=f).
  rewrite (proj2 (BottomCompare.agrees _ _) eq_refl). split;[auto|reflexivity].
Qed.

Theorem general u t f : executes u t f <->
  charge u t<=f /\ typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff. split.
  - intros (e & ok & run). apply public in ok as (le & ty & ->).
    apply checking in run. auto.
  - intros [[le query_ok] ty]. exists (rows u t). rewrite public,checking. auto.
Qed.

Lemma context G t H : Arrows.scoped (length G) t ->
  DLeafDecide.synth bit (G++H) t=DLeafDecide.synth bit G t.
Proof.
  induction t as [i|a t ih|x ix y iy] in G|-*;cbn [Arrows.scoped DLeafDecide.synth].
  - intro lt. now rewrite nth_error_app1.
  - intro sc. f_equal. exact (ih (a::G) sc).
  - intros [f arg]. now rewrite ix,iy.
Qed.

Theorem exact u t f : Arrows.scoped 0 t ->
  (executes u t f <-> charge u t<=f /\ typed (DLeafSimple.compatible bit) [] t u).
Proof.
  intro sc. rewrite general.
  pose proof (@context [] t [Twins.b] sc) as eq. cbn [List.app] in eq.
  split;intros [room ty];split;try assumption;apply AtomProof.of_synth.
  - rewrite <-eq. now apply DLeafDecide.computes.
  - rewrite eq. now apply DLeafDecide.computes.
Qed.

Print Assumptions inside.
Print Assumptions program.
Print Assumptions link_step.
Print Assumptions link_result.
Print Assumptions two.
Print Assumptions link_check.
Print Assumptions forward.
Print Assumptions public.
Print Assumptions checking.
Print Assumptions general.
Print Assumptions context.
Print Assumptions exact.
