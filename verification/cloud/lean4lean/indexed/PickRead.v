(** Decode selected names against a shared dictionary in chronological
    order. Only the first visible binding at each name is consulted. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require StreamRead StreamReadTable ComposeAdmit ComposeInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint locate (ns:list name) n : option nat :=
  match ns with
  | []=>None
  | m::rest=>if name_eqb n m then Some 0 else option_map S (locate rest n)
  end.
Lemma position ns n i : locate ns n=Some i -> i<length ns /\ n=at_name ns i.
Proof.
  induction ns as [|x ns ih] in i|-*;[discriminate|].
  cbn [locate length]. destruct (name_eqb n x) eqn:e.
  - intro hit. injection hit as <-. split;[lia|now apply name_eqb_eq].
  - destruct (locate ns n) as [j|];[|discriminate]. intro hit. injection hit as <-.
    destruct (ih j eq_refl) as [lt ->]. split;[lia|reflexivity].
Qed.
Lemma present ns n : In n ns -> exists i, locate ns n=Some i.
Proof.
  induction ns as [|x ns ih];[contradiction|]. cbn [locate]. intros [->|h].
  - rewrite name_eqb_refl. now exists 0.
  - destruct (name_eqb n x);[now exists 0|].
    destruct (ih h) as [i e]. rewrite e. now exists (S i).
Qed.
Lemma inverse ns i : separate ns -> i<length ns -> locate ns (at_name ns i)=Some i.
Proof.
  intros apart li. destruct (@present ns (at_name ns i) (nth_In ns NameAnon li)) as [j eq].
  destruct (position eq) as [lj same].
  rewrite eq. now rewrite (proj1 (NoDup_nth ns NameAnon) apart i j li lj same).
Qed.
Fixpoint unique (ns:list name) :=
  match ns with
  | []=>true
  | n::rest=>match locate rest n with None=>unique rest | _=>false end
  end.
Lemma dictionary ns : unique ns=true <-> separate ns.
Proof.
  unfold separate. induction ns as [|n ns ih];[split;constructor|].
  cbn [unique]. rewrite NoDup_cons_iff. destruct (locate ns n) as [i|] eqn:e.
  - destruct (position e) as [lt ->].
    split;[discriminate|intros [no _];exfalso;apply no;apply nth_In;assumption].
  - rewrite ih. split;[|tauto]. split;[|assumption].
    intro h. destruct (@present ns n h) as [j hit]. congruence.
Qed.

Section Selected.
Variable ns:list name.
Fixpoint decode (x:expr) : option word :=
  match x with
  | EBVar 0=>Some []
  | EApp (EConst n []) u=>
    match locate ns n,decode u with
    | Some i,Some w=>Some (i::w)
    | _,_=>None
    end
  | _=>None
  end.
Lemma encode w : separate ns -> below (length ns) w ->
  decode (calls ns w (EBVar 0))=Some w.
Proof.
  intros apart small. induction small as [|i w lt _ ih];[reflexivity|].
  cbn [calls call decode]. now rewrite (@inverse ns i apart lt),ih.
Qed.
Lemma decoded x w : decode x=Some w -> x=calls ns w (EBVar 0) /\ below (length ns) w.
Proof.
  induction x in w|-*;try discriminate;cbn [decode].
  - destruct n;[|discriminate]. intro hit. injection hit as <-. split;constructor.
  - destruct x1;try discriminate. destruct l;try discriminate.
    destruct (locate ns n) as [i|] eqn:e;[|discriminate].
    destruct (decode x2) as [u|];[|discriminate].
    intro hit. injection hit as <-. destruct (IHx2 _ eq_refl) as [-> ok].
    destruct (position e) as [lt ->]. split;[reflexivity|now constructor].
Qed.

Definition row a i (d:declaration) :=
  match d with
  | Build_declaration n [] ty (Some (ELam NameAnon BDefault x b)) DDefinition HintOpaque =>
    if name_eqb n (at_name ns i) && StreamRead.same (D a) ty && StreamRead.same a x
    then decode b else None
  | _=>None
  end.

Lemma row_iff a i d w : separate ns ->
  (row a i d=Some w <-> d=node ns a i w /\ below (length ns) w).
Proof.
  intro apart. split.
  - destruct d as [n ps ty v k h]. unfold row.
    repeat match goal with |- context [match ?e with _=>_ end] =>
      destruct e eqn:?; try discriminate end.
    intro ok. apply decoded in ok as [-> small].
    match goal with H : (_ && _ && _)=true |- _ =>
      rewrite !andb_true_iff,!StreamRead.exact in H;destruct H as [[hit ->] ->];
      apply name_eqb_eq in hit;subst n end. auto.
  - intros [-> small]. unfold row,node,exposed,entry,value. rewrite name_eqb_refl,
      (proj2 (StreamRead.exact (D a) _) eq_refl),(proj2 (StreamRead.exact a _) eq_refl).
    now apply encode.
Qed.

Fixpoint visible a env (gs:graph) :=
  match gs with
  | []=>True
  | w::xs=>visible a env xs /\ find_decl (at_name ns (length xs)) env=Some (node ns a (length xs) w)
  end.
Lemma lookup a env gs i : visible a env gs -> i<length gs ->
  exists w, find_decl (at_name ns i) env=Some (node ns a i w).
Proof.
  induction gs as [|w xs ih];cbn [length visible];[lia|].
  intros [old hit] lt. destruct (Nat.eq_dec i (length xs)) as [->|ne].
  - now exists w.
  - apply ih;[assumption|lia].
Qed.

Definition slot a env i :=
  match find_decl (at_name ns i) env with
  | None=>None
  | Some d=>
    match row a i d with
    | None=>None
    | Some w=>if ComposeAdmit.test i w then Some w else None
    end
  end.
Lemma slot_iff a env i w : separate ns -> i<=length ns ->
  (slot a env i=Some w <-> below i w /\ find_decl (at_name ns i) env=Some (node ns a i w)).
Proof.
  intros apart len. unfold slot. split.
  - destruct (find_decl _ env) as [d|];[|discriminate].
    destruct (row a i d) as [u|] eqn:read;[|discriminate].
    destruct (ComposeAdmit.test i u) eqn:vis;[|discriminate].
    intro yes. injection yes as <-. split;[now apply ComposeInfer.inside|].
    now apply row_iff in read as [-> _].
  - intros [ok ->]. rewrite (proj2 (row_iff a i _ w apart)).
    + unfold ComposeAdmit.test. now rewrite (proj2 (ComposeInfer.inside i w) ok).
    + split;[reflexivity|]. eapply Forall_impl;[|exact ok]. cbn. intros;lia.
Qed.

Fixpoint prefix a env n : option graph :=
  match n with
  | 0=>Some []
  | S i=>match prefix a env i,slot a env i with
         | Some gs,Some w=>Some (w::gs)
         | _,_=>None
         end
  end.
Lemma recover a env n gs : separate ns -> n<=length ns ->
  (prefix a env n=Some gs <-> length gs=n /\ valid gs /\ visible a env gs).
Proof.
  intros apart. induction n as [|n ih] in gs|-*;intro len.
  - destruct gs;[|split;[discriminate|intros [bad _];discriminate]]. split;[intro;repeat split|reflexivity].
  - cbn [prefix]. split.
    + destruct (prefix a env n) as [xs|] eqn:old;[|discriminate].
      destruct (slot a env n) as [w|] eqn:read;[|discriminate].
      intro yes. injection yes as <-.
      destruct (proj1 (ih xs ltac:(lia)) eq_refl) as [size [ok vis]].
      apply slot_iff in read;try assumption;try lia.
      cbn [valid length visible]. rewrite size. tauto.
    + destruct gs as [|w xs];[intros [bad _];discriminate|].
      cbn [valid length visible]. intros [size [[bound ok] [vis hit]]].
      injection size as size. subst n. rewrite (proj2 (ih xs ltac:(lia)) (conj eq_refl (conj ok vis))),
        (proj2 (@slot_iff a env (length xs) w apart ltac:(lia)) (conj bound hit)). reflexivity.
Qed.

Definition accept a env := if unique ns then prefix a env (length ns) else None.
Theorem slice a env gs : accept a env=Some gs <->
  separate ns /\ length gs=length ns /\ valid gs /\ visible a env gs.
Proof.
  unfold accept. rewrite <-dictionary. destruct (unique ns) eqn:h.
  - rewrite recover by (try lia;now apply dictionary). tauto.
  - split;[discriminate|intros [bad _];discriminate].
Qed.
End Selected.

Print Assumptions position.
Print Assumptions present.
Print Assumptions inverse.
Print Assumptions dictionary.
Print Assumptions encode.
Print Assumptions decoded.
Print Assumptions row_iff.
Print Assumptions lookup.
Print Assumptions slot_iff.
Print Assumptions recover.
Print Assumptions slice.
