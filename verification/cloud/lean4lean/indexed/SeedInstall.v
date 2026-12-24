(** Generate all declarations in the compact example. Each alias
    references the preceding declaration at its inferred signature.
    The admission budget depends on the annotation alone. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Arrows BottomWorld PrefixMatchAlias BottomView BottomSelf
  PrefixMatchBridge MotiveDeclHistory SpineInfer PolicyLink SeedGraph SeedCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SeedTower.
From Joint Require BottomAdmit BottomHistory BottomEntry BottomCompare HorizonAdmit
  AfterRun ReferenceInfer BottomCheck.
From LeanPort Require Import Primitives.

Definition value b i :=
  match i with 0=>body (ident (D b)) | S k=>const (index k) end.
Definition node b i := entry exposed (index i) [] (paint (D (D b))) (value b i).
Definition request b i := submit exposed (index i) [] (paint (D (D b))) (value b i).
Fixpoint table b m :=
  match m with 0=>[node b 0] | S j=>node b (S j)::table b j end.
Fixpoint inputs b m :=
  match m with 0=>[request b 0] | S j=>inputs b j++[request b (S j)] end.

Lemma size b m : length (inputs b m)=S m /\ length (table b m)=S m.
Proof.
  induction m as [|m [a c]];[now split|].
  cbn [inputs table length]. rewrite length_app,a,c. cbn [length]. lia.
Qed.

Lemma distinct i j : i<>j -> name_eqb (index i) (index j)=false.
Proof.
  intro neq. destruct (name_eqb (index i) (index j)) eqn:e;[|reflexivity].
  exfalso. apply name_eqb_eq in e. injection e as eq. apply neq. now apply Nat2N.inj.
Qed.

Lemma lookup b m i : find_decl (index i) (table b m)=
  if i<=?m then Some (node b i) else None.
Proof.
  induction m as [|m ih].
  - destruct i;reflexivity.
  - change ((if name_eqb (index i) (index (S m)) then Some (node b (S m))
       else find_decl (index i) (table b m))=if i<=?S m then Some (node b i) else None).
    destruct (Nat.eq_dec i (S m)) as [->|neq].
    + now rewrite name_eqb_refl,Nat.leb_refl.
    + rewrite (distinct neq),ih. destruct (Nat.leb_spec i m),(Nat.leb_spec i (S m));auto;lia.
Qed.

Lemma hit b m i : i<=m -> find_decl (index i) (table b m)=Some (node b i).
Proof. intro le. now rewrite lookup,(proj2 (Nat.leb_le _ _) le). Qed.

Lemma head_label b m : SeedGraph.label (tower b m)=index m.
Proof. destruct m;reflexivity. Qed.

Lemma available b m i : i<=m -> installed (table b m) (tower b i).
Proof.
  induction i as [|i ih];intro le.
  - split;[|exact I]. exact (hit b le).
  - split;[|apply ih;lia]. unfold present. rewrite head_label. exact (hit b le).
Qed.

Theorem closed b m n : linked (table b m) 0 (example b m n).
Proof.
  induction n as [|n ih];[cbn;lia|]. split;[apply available;lia|exact ih].
Qed.

Definition base_fuel b := BottomAdmit.cost exposed (ident (D b)) (D (D b)).
Definition alias_fuel b := Nat.max 2 (BottomCompare.bill (D (D b)) (D (D b))).

Lemma same_fuel b : base_fuel b=alias_fuel b.
Proof.
  change (Nat.max 2 (Nat.max 2 (alias_fuel b))=alias_fuel b).
  unfold alias_fuel. lia.
Qed.

Lemma initial b f : base_fuel b<=f ->
  admit f [] (request b 0)=Accept (table b 0).
Proof.
  intro le. apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
  split;[right;reflexivity|]. split;[exact le|reflexivity].
Qed.

Lemma infer_alias b m f :
  infer (S f) (table b m) [] empty_context (const (index m))=Accept (paint (D (D b))).
Proof. exact (@ReferenceInfer.lookup _ _ exposed _ (value b m) f empty_context true
  (hit b (Nat.le_refl m))). Qed.

Lemma checked_alias b m f : alias_fuel b<=f ->
  check f (table b m) [] empty_context (const (index m)) (paint (D (D b)))=Accept tt.
Proof.
  unfold alias_fuel. intro le. apply Nat.max_lub_iff in le as [two bill].
  unfold check. rewrite BottomCheck.sort,(proj2 (Nat.leb_le _ _) two).
  destruct f as [|f];[lia|]. rewrite infer_alias. cbn [Syntax.bind].
  rewrite BottomCheck.conversion,(proj2 (Nat.leb_le _ _) bill).
  now rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
Qed.

Lemma extend b m f : alias_fuel b<=f ->
  admit f (table b m) (request b (S m))=Accept (table b (S m)).
Proof.
  intro le. assert (two:2<=f) by (unfold alias_fuel in le;lia).
  unfold request,exposed,submit,admit,checked_constant.
  rewrite BottomEntry.head,lookup,(proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r m)),
    (proj2 (Nat.leb_le _ _) two),HorizonAdmit.ordinary by reflexivity.
  cbn [value Syntax.bind]. rewrite checked_alias by exact le. reflexivity.
Qed.

Theorem public b m f : alias_fuel b<=f ->
  check_declarations f [] (inputs b m)=Accept (table b m).
Proof.
  intro step. induction m as [|m ih].
  - cbn [inputs check_declarations]. rewrite initial by (rewrite same_fuel;exact step). reflexivity.
  - cbn [inputs]. apply AfterRun.snoc. exists (table b m). split;[assumption|now apply extend].
Qed.

Theorem certified_table b m : certifiable (table b m).
Proof.
  induction m as [|m [tr [E state]]].
  - apply (proj2 (BottomHistory.histories PrefixMatchBridge.start (index 0) exposed
      (ident (D b)) (D (D b)))). split;[reflexivity|right;reflexivity].
  - assert (special:specialize_to (S (alias_fuel b)) (table b m) exposed
      (index (S m)) [] (index m) []=Accept (table b (S m))).
    { unfold specialize_to. change (EConst (index m) []) with (const (index m)).
      rewrite infer_alias. exact (@extend b m _ (Nat.le_succ_diag_r _)). }
    destruct (@PrefixMatchAlias.reference _ _ _ _ exposed (index (S m)) [] (index m) [] _
      state eq_refl special) as (v & F & cert & _).
    now exists (result_decl exposed v::tr),F.
Qed.

Theorem exact_budget b m f :
  (exists e,check_declarations f [] (inputs b m)=Accept e) <-> alias_fuel b<=f.
Proof.
  split;[|intro le;exists (table b m);now apply public].
  induction m as [|m ih];intros [e run].
  - cbn [inputs check_declarations] in run.
    destruct (admit f [] (request b 0)) as [u| |] eqn:ok;try discriminate.
    apply BottomEntry.accepted in ok as (_ & _ & _ & le & _). rewrite <-same_fuel. exact le.
  - cbn [inputs] in run. apply AfterRun.snoc in run as (u & old & _). apply ih. now exists u.
Qed.

Print Assumptions size.
Print Assumptions distinct.
Print Assumptions lookup.
Print Assumptions hit.
Print Assumptions head_label.
Print Assumptions available.
Print Assumptions closed.
Print Assumptions same_fuel.
Print Assumptions initial.
Print Assumptions infer_alias.
Print Assumptions checked_alias.
Print Assumptions extend.
Print Assumptions public.
Print Assumptions certified_table.
Print Assumptions exact_budget.
