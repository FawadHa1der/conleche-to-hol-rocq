(** Each reached call contributes one occurrence of a previously available
    price. Drop calls of price zero and the suffix after a blocked call.
    Unreadable rows still occupy a slot, filled by an unused empty word.
    This projection preserves the expansion count only. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Declarations.
From Joint Require Import ComposeData.
From Joint Require ComposeTable SeedTower.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import CostTable.
From Bridge Require Chronology Double.
From Live Require Needed Gates.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition width d :=
  match read [d] (decl_name d) with
  | Some (Forward u)=>length u
  | _=>0
  end.
Definition calls env := fold_right Nat.add 0 (map width env).

Definition covers (ss:list nat) (tbl:rows) :=
  forall x,Needed.price tbl x=0 \/ In (Needed.price tbl x) ss.

Lemma select ss tbl : covers ss tbl -> forall w:list name,
  exists v,below (length ss) v /\ length v<=length w /\
    pay ss v=Gates.total (map (Needed.price tbl) w).
Proof.
  intro good. induction w as [|x w (v&ok&len&eq)].
  - exists []. split;[constructor|split;reflexivity].
  - unfold Gates.total in *. cbn [map fold_right]. destruct (good x) as [zero|hit].
    + exists v. rewrite zero. split;[exact ok|]. split;[cbn [length];lia|exact eq].
    + apply In_nth with (d:=0) in hit as (j & lt & price).
      exists (j::v). split;[now constructor|]. split;[cbn [length];lia|].
      cbn [pay]. now rewrite price,eq.
Qed.

Lemma word_cost ss tbl w : covers ss tbl ->
  exists v,below (length ss) v /\ length v<=length w /\
    pay ss v=N.to_nat (fst (plan tbl w)).
Proof.
  intro good. rewrite Needed.charge_visited.
  destruct (@select ss tbl good (Needed.visited tbl w)) as (v & ok & len & same).
  destruct (Needed.initial_segment tbl w) as [suffix eq].
  exists v. split;[exact ok|]. split;[rewrite eq,length_app;lia|exact same].
Qed.

Lemma one ss tbl d : covers ss tbl ->
  exists v,below (length ss) v /\ length v<=width d /\
    (N.to_nat (fst (charge tbl (decl_name d) (read [d] (decl_name d))))=0 \/
     N.to_nat (fst (charge tbl (decl_name d) (read [d] (decl_name d))))=S (pay ss v)).
Proof.
  intro good. unfold width. destruct (read [d] (decl_name d)) as [[| |u]|].
  1,2,4: exists [];split;[constructor|split;[reflexivity|left;reflexivity]].
  destruct (@word_cost ss tbl u good) as (v & ok & len & eq).
  exists v. split;[exact ok|]. split;[exact len|]. right.
  cbn [charge bump fst]. now rewrite N2Nat.inj_succ,eq.
Qed.

Lemma compile env :
  exists gs,valid gs /\ length gs=length env /\
    fold_right Nat.add 0 (map (@length nat) gs)<=calls env /\
    covers (scores gs) (table env).
Proof.
  induction env as [|d env (gs & ok & len & size & hit)].
  - exists []. split;[exact I|]. split;[reflexivity|]. split;[reflexivity|].
    intro x. left. reflexivity.
  - destruct (@one (scores gs) (table env) d hit) as (v & good & bound & eq).
    rewrite scores_length in good. exists (v::gs). split;[now split|].
    split;[cbn [length];congruence|]. split.
    + unfold calls in *. cbn [map fold_right]. lia.
    + intro x. unfold Needed.price. cbn [scores table lookup].
      destruct (name_eqb x (decl_name d)).
      * destruct eq as [zero|succ];[now left|right;apply in_or_app;right;now left].
      * destruct (hit x) as [zero|mem];[now left|right;apply in_or_app;now left].
Qed.

Theorem project_valid env w ds r :
  Chronology.ordered env -> decide env w=Some (ds,r) ->
  exists gs v,length gs=length env /\
    fold_right Nat.add 0 (map (@length nat) gs)<=calls env /\ length v<=length w /\
    valid gs /\ below (length gs) v /\ pay (scores gs) v=length ds.
Proof.
  intros ord hit. destruct (compile env) as (gs & ok & len & size & good).
  destruct (@word_cost _ _ w good) as (v & vis & bound & price).
  rewrite scores_length in vis. rewrite (@CostTable.exact env w ds r ord hit) in price.
  cbn [fst] in price. rewrite Nat2N.id in price. exists gs,v. now repeat split.
Qed.

Theorem project env w ds r :
  Chronology.ordered env -> decide env w=Some (ds,r) ->
  exists gs v,length gs=length env /\
    fold_right Nat.add 0 (map (@length nat) gs)<=calls env /\
    length v<=length w /\ pay (scores gs) v=length ds.
Proof.
  intros ord hit. destruct (@project_valid env w ds r ord hit)
    as (gs & v & len & size & bound & _ & _ & price).
  exists gs,v. now repeat split.
Qed.

Lemma node_width a j w : width (ComposeTable.node a j w)=length w.
Proof.
  unfold width,read. cbn [find_decl]. rewrite name_eqb_refl.
  change (match option_map Forward (parse (ComposeTable.calls w (EBVar 0))) with
          | Some (Forward u)=>length u | _=>0 end=length w).
  rewrite Double.spell,encode. apply length_map.
Qed.

Theorem concrete a gs :
  calls (ComposeTable.table a gs)=fold_right Nat.add 0 (map (@length nat) gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|]. unfold calls in *.
  cbn [ComposeTable.table map fold_right]. now rewrite node_width,ih.
Qed.

Print Assumptions select.
Print Assumptions word_cost.
Print Assumptions one.
Print Assumptions compile.
Print Assumptions project_valid.
Print Assumptions project.
Print Assumptions node_width.
Print Assumptions concrete.
