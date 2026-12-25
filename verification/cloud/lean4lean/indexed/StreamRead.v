(** The scanner reads numeric names through find_decl. Other declarations
    may interleave the rows. Binder names, binder annotations, hints and
    parameter lists are checked literally. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData ComposeTable.
From Joint Require ComposeCert ComposeAdmit ComposeInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint norm (a:Arrows.tree) :=
  match a with leaf _=>leaf 0 | arr x y=>arr (norm x) (norm y) end.
Fixpoint domain (x:expr) : option Arrows.tree :=
  match x with
  | EPi NameAnon BDefault u v =>
    match domain u,domain v with
    | Some a,Some b=>Some (arr a b)
    | _,_=>match u,v with ESort LZero,EBVar 0=>Some (leaf 0) | _,_=>None end
    end
  | _=>None
  end.

Lemma erase a : paint (norm a)=paint a.
Proof. induction a;[reflexivity|cbn [norm paint];now rewrite IHa1,IHa2]. Qed.

Lemma recover a : domain (paint a)=Some (norm a).
Proof. induction a;[reflexivity|cbn [domain paint];now rewrite IHa1,IHa2]. Qed.

Local Ltac cases :=
  repeat match goal with |- context [match ?e with _=>_ end] =>
    destruct e eqn:?; try discriminate
  end.

Lemma sound x a : domain x=Some a -> x=paint a.
Proof.
  induction x in a|-*;try discriminate. cbn [domain].
  destruct n,b;try discriminate.
  destruct (domain x1) eqn:one, (domain x2) eqn:two.
  { intro e. injection e as <-. cbn [paint]. now rewrite (IHx1 _ eq_refl), (IHx2 _ eq_refl). }
  all:cases;intro e;injection e as <-;reflexivity.
Qed.

Definition tree_dec (a b:Arrows.tree) : {a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.

Definition same (a:Arrows.tree) (x:expr) :=
  match domain x with
  | Some b=>if tree_dec b (norm a) then true else false
  | None=>false
  end.

Lemma exact a x : same a x=true <-> x=paint a.
Proof.
  unfold same. split.
  - destruct (domain x) as [b|] eqn:r;[|discriminate].
    destruct (tree_dec b (norm a)) as [->|];[|discriminate].
    intro. rewrite <-erase. now apply sound.
  - intros ->. rewrite recover. destruct (tree_dec _ _);congruence.
Qed.

Fixpoint body_word (x:expr) : option word :=
  match x with
  | EBVar 0=>Some []
  | EApp (EConst (NameNum NameAnon j) []) u=>
    option_map (cons (N.to_nat j)) (body_word u)
  | _=>None
  end.

Lemma word_in w : body_word (calls w (EBVar 0))=Some w.
Proof.
  induction w as [|i w ih];[reflexivity|].
  cbn [calls call index body_word]. now rewrite ih,Nat2N.id.
Qed.
Lemma word_out x w : body_word x=Some w -> x=calls w (EBVar 0).
Proof.
  induction x in w|-*;try discriminate;cbn [body_word].
  - destruct n;[intro eq;injection eq as <-;reflexivity|discriminate].
  - destruct x1;try discriminate. destruct n;try discriminate.
    destruct n;try discriminate. destruct l;try discriminate.
    destruct (body_word x2) eqn:ok;[|discriminate]. intro eq. injection eq as <-.
    cbn [calls]. unfold call,index. now rewrite N2Nat.id,(IHx2 _ eq_refl).
Qed.


Definition row a i (d:declaration) :=
  match d with
  | Build_declaration n [] ty (Some (ELam NameAnon BDefault x b)) DDefinition HintOpaque =>
    if name_eqb n (index i) && same (D a) ty && same a x then body_word b else None
  | _=>None
  end.

Lemma row_in a i w : row a i (node a i w)=Some w.
Proof.
  unfold row,node,exposed,entry,value. rewrite name_eqb_refl,
    (proj2 (exact (D a) _) eq_refl),(proj2 (exact a _) eq_refl). apply word_in.
Qed.

Lemma row_out a i d w : row a i d=Some w -> d=node a i w.
Proof.
  destruct d as [n ps ty v k h]. unfold row. cases.
  intro ok. apply word_out in ok.
  match goal with H : (_ && _ && _)=true |- _ =>
    rewrite !andb_true_iff,!exact in H;destruct H as [[hit ->] ->];
    apply name_eqb_eq in hit;subst n
  end. rewrite ok. reflexivity.
Qed.

Definition slot a env i :=
  match find_decl (index i) env with
  | None=>None
  | Some d=>
    match row a i d with
    | None=>None
    | Some w=>if ComposeAdmit.test i w then Some w else None
    end
  end.
Theorem slot_iff a env i w :
  slot a env i=Some w <->
    below i w /\ find_decl (index i) env=Some (node a i w).
Proof.
  unfold slot. split.
  - destruct (find_decl _ env) as [d|];[|discriminate].
    destruct (row a i d) as [u|] eqn:read;[|discriminate].
    destruct (ComposeAdmit.test i u) eqn:vis;[|discriminate].
    intro yes. injection yes as <-. split;[now apply ComposeInfer.inside|].
    f_equal. now apply row_out.
  - intros [ok ->]. rewrite row_in. unfold ComposeAdmit.test. now rewrite (proj2 (ComposeInfer.inside i w) ok).
Qed.

Fixpoint accept a env n : option graph :=
  match n with
  | 0=>Some []
  | S i=>match accept a env i,slot a env i with
         | Some gs,Some w=>Some (w::gs)
         | _,_=>None
         end
  end.
Definition visible a env gs := forall i w,
  i<length gs -> find_decl (index i) (table a gs)=Some (node a i w) ->
    find_decl (index i) env=Some (node a i w).

Lemma extend a env gs w :
  visible a env (w::gs) <->
  visible a env gs /\ find_decl (index (length gs)) env=Some (node a (length gs) w).
Proof.
  split.
  - intro all. split.
    + intros i v lt hit. apply all;[cbn [length];lia|now rewrite prior].
    + apply all;[cbn [length];lia|].
      change ((if name_eqb (index (length gs)) (index (length gs)) then Some (node a (length gs) w)
        else find_decl (index (length gs)) (table a gs))=Some (node a (length gs) w)).
      now rewrite name_eqb_refl.
  - intros [old new] i v lt hit. cbn [length] in lt.
    destruct (Nat.eq_dec i (length gs)) as [->|ne].
    + change ((if name_eqb (index (length gs)) (index (length gs)) then Some (node a (length gs) w)
        else find_decl (index (length gs)) (table a gs))=Some (node a (length gs) v)) in hit.
      now rewrite name_eqb_refl,<-new in hit.
    + rewrite prior in hit by lia. apply old;[lia|assumption].
Qed.

Theorem slice a env n gs :
  accept a env n=Some gs <-> length gs=n /\ valid gs /\ visible a env gs.
Proof.
  induction n as [|n ih] in gs|-*.
  - destruct gs;[|split;[discriminate|intros [bad _];discriminate]].
    split;[|reflexivity]. intro. repeat split. intros i w lt. inversion lt.
  - cbn [accept]. split.
    + destruct (accept a env n) as [xs|] eqn:old;[|discriminate].
      destruct (slot a env n) as [w|] eqn:read;[|discriminate].
      intro yes. injection yes as <-.
      destruct (proj1 (ih xs) eq_refl) as [len [ok vis]].
      apply slot_iff in read. rewrite extend. cbn [valid length]. rewrite len. tauto.
    + destruct gs as [|w xs];[intros [bad _];discriminate|].
      rewrite extend. cbn [valid length]. intros [len [[bound ok] [vis hit]]].
      injection len as len. subst n. rewrite (proj2 (ih xs) (conj eq_refl (conj ok vis))),
        (proj2 (slot_iff a env (length xs) w) (conj bound hit)). reflexivity.
Qed.

Print Assumptions erase.
Print Assumptions recover.
Print Assumptions sound.
Print Assumptions exact.
Print Assumptions word_in.
Print Assumptions word_out.
Print Assumptions row_in.
Print Assumptions row_out.
Print Assumptions slot_iff.
Print Assumptions extend.
Print Assumptions slice.
