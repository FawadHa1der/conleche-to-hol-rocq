(** In the bottom interpretation every leaf has the same type. In this
    fragment a two-valued model decides inhabitation, including open
    contexts. A true tree has a closed inhabitant. A false tree has a
    closed map to the common leaf. This relies on one leaf class and
    cannot be inferred for arbitrary assignments of distinct atoms. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import Arrows BottomWorld.
From Joint Require DLeafSimple.
From Least Require NoArgument.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation derives := (typed (DLeafSimple.compatible bit)).
Fixpoint truth (a:tree):bool :=
  match a with
  | leaf _=>false
  | arr u v=>negb (truth u) || truth v
  end.

Lemma semantic a : truth a=true <-> NoArgument.valid a.
Proof.
  induction a as [i|a ia b ib].
  - split;[discriminate|intro bad;contradiction].
  - change (negb (truth a) || truth b=true <-> (NoArgument.valid a -> NoArgument.valid b)).
    rewrite <-ia,<-ib. destruct (truth a),(truth b);cbn;intuition discriminate.
Qed.

(** Use a refuter against the assumption at index k, adding as many
    binders as the target requires. *)
Fixpoint discharge (e:tm tree) (k:nat) (b:tree) : tm tree :=
  match b with
  | leaf _=>app e (var k)
  | arr d r=>lam d (discharge e (S k) r)
  end.

Lemma use_false a e k b G : (forall H,derives H e (arr a (leaf 0))) ->
  nth_error G k=Some a -> derives G (discharge e k b) b.
Proof.
  intro refute. induction b as [i|d _ r ih] in k,G|-*;intro slot.
  - apply (@changeT _ _ _ (leaf 0));[|reflexivity].
    apply (@elimT _ _ a);[apply refute|now apply lookup].
  - apply introT. apply ih. exact slot.
Qed.

Fixpoint witness (a:tree):tm tree :=
  match a with
  | leaf i=>lam (leaf i) (var 0)
  | arr u v=>
    if truth v then lam u (witness v)
    else if truth u then
      lam (arr u v) (app (witness v) (app (var 0) (witness u)))
    else lam u (discharge (witness u) 0 v)
  end.

Definition target a:=if truth a then a else arr a (leaf 0).

Theorem construct a G : derives G (witness a) (target a).
Proof.
  unfold target. induction a as [i|a ia b ib] in G|-*.
  - apply introT. apply (@changeT _ _ _ (leaf i));[apply lookup|];reflexivity.
  - cbn [truth witness].
    destruct (truth b) eqn:v.
    + rewrite orb_true_r. apply introT. apply ib.
    + destruct (truth a) eqn:u.
      * apply introT. apply (@elimT _ _ b);[apply ib|].
        apply (@elimT _ _ a);[apply lookup;reflexivity|apply ia].
      * apply introT. apply (@use_false a);[exact ia|reflexivity].
Qed.

Theorem inhabit a G : truth a=true -> derives G (witness a) a.
Proof. intro yes. pose proof (construct a G) as h. unfold target in h. now rewrite yes in h. Qed.

Theorem refute a G : truth a=false -> derives G (witness a) (arr a (leaf 0)).
Proof. intro no. pose proof (construct a G) as h. unfold target in h. now rewrite no in h. Qed.

Theorem yes a : truth a=true <-> exists t,derives [] t a.
Proof.
  split;[intro h;exists (witness a);now apply inhabit|].
  intros [x ty]. apply semantic. apply (NoArgument.sound ty). constructor.
Qed.

Theorem argument a b : (exists x,derives [arr a b] x a) <-> truth a=true.
Proof.
  split;[|intro ok;exists (witness a);now apply inhabit].
  intros [x ty]. destruct (truth a) eqn:eq;[reflexivity|].
  assert (no:~NoArgument.valid a) by (rewrite <-semantic;congruence).
  exfalso. apply no. apply (NoArgument.sound ty). constructor;[|constructor].
  intro h. contradiction.
Qed.

Fixpoint available G : option (nat*tree) :=
  match G with
  | []=>None
  | a::G=>if truth a then option_map (fun z=>(S (fst z),snd z)) (available G)
          else Some (0,a)
  end.

Lemma found G k a : available G=Some (k,a) -> nth_error G k=Some a /\ truth a=false.
Proof.
  induction G as [|u G ih] in k,a|-*;[discriminate|].
  cbn [available]. destruct (truth u) eqn:e.
  - destruct (available G) as [[j b]|];[|discriminate].
    intro some. injection some as <- <-. exact (ih j b eq_refl).
  - intro some. injection some as <- <-. auto.
Qed.

Lemma missing G : available G=None -> Forall NoArgument.valid G.
Proof.
  induction G as [|u G ih];[constructor|].
  cbn [available]. destruct (truth u) eqn:e;[|discriminate].
  destruct (available G);[discriminate|].
  constructor;[now apply semantic|auto].
Qed.

Definition choose G a :=
  match available G with
  | Some (k,u)=>discharge (witness u) k a
  | None=>witness a
  end.

Theorem complete G a : (Forall NoArgument.valid G -> NoArgument.valid a) ->
  derives G (choose G a) a.
Proof.
  intro implies. unfold choose. destruct (available G) as [[k u]|] eqn:h.
  - destruct (@found G k u h) as [slot no]. apply (@use_false u);[|exact slot].
    intro H. now apply refute.
  - apply inhabit,semantic,implies,missing. exact h.
Qed.

Theorem exact G a : (exists t,derives G t a) <->
  (Forall NoArgument.valid G -> NoArgument.valid a).
Proof.
  split;[intros [x ty];now apply (NoArgument.sound ty)|].
  intro implies. exists (choose G a). now apply complete.
Qed.

Print Assumptions semantic.
Print Assumptions use_false.
Print Assumptions construct.
Print Assumptions inhabit.
Print Assumptions refute.
Print Assumptions yes.
Print Assumptions argument.
Print Assumptions found.
Print Assumptions missing.
Print Assumptions complete.
Print Assumptions exact.
