(** Both first-reply classes have A+3 pairs. Charge the surviving
    pairs against their respective second lists, using the joint
    loss bound for the first. The two replies may coincide. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight ManyWorld.
From Joint Require PeakStatic PeakMachine SidePack SideWeight ManyAllowed
  MarkerSplit PairForceCount Phases.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation c k := (S (S (width 1 k))).
Local Abbreviation kept := SideWeight.kept.
Local Abbreviation losses := SideWeight.losses.

Lemma ready k u xs ps : Forall (valid k) ps ->
  Forall (SidePack.witness 1 k (c k) xs (answer xs u)) (kept u xs ps).
Proof.
  rewrite !Forall_forall. intros all p mem.
  apply filter_In in mem as [m ok]. destruct (@SideWeight.agree u xs p ok) as [l r].
  specialize (all p m). unfold valid in all. unfold SidePack.witness. tauto.
Qed.

Lemma count k j l : j<k -> length (pairs k j l)=amount 1 k+3.
Proof.
  intro jl. unfold pairs. rewrite !length_cons,length_map.
  pose proof (@PairForceCount.narrow k j jl). lia.
Qed.

Theorem charge k D H n (P:VLevel->Prop) xs (ys:list nat->list (list nat))
    (read:list nat->list nat->bool) (allowed:list nat->Prop)
    (u:bool->VLevel) (ps:bool->list (VLevel*VLevel)) :
  c k<=D -> (forall v,depth v=D -> P v) ->
  (forall r,length xs+length (ys r)<=n /\ bounded H (ys r)) ->
  (forall v,vlevel_wf (width 1 k) v -> P v ->
    let r:=answer xs v in read r (answer (ys r) v)=true <-> total 1 k v) ->
  Forall allowed xs ->
  (forall b,length (ps b)=amount 1 k+3) ->
  (forall b,Forall (valid k) (ps b)) ->
  (forall b,SidePack.one H (ps b)) ->
  (forall x,allowed x -> losses (u true) x (ps true)+losses (u false) x (ps false)<=2) ->
  amount 1 k+3<=n.
Proof.
  intros room inc budget ok all size good single limit.
  assert (bound:forall b,length xs+length (kept (u b) xs (ps b))<=n).
  { intro b. destruct (budget (answer xs (u b))) as [len safe].
    eapply Nat.le_trans;[apply Nat.add_le_mono_l|exact len].
    apply (@SidePack.path 1 k (c k) D H P xs ys read (answer xs (u b))
      (kept (u b) xs (ps b)) room inc safe ok (@ready k (u b) xs (ps b) (good b))).
    intros x fit. eapply Nat.le_trans;[apply SideWeight.narrow|exact (single b x fit)]. }
  pose proof (@SideWeight.combined allowed u ps xs all limit) as joint.
  rewrite !size in joint. pose proof (bound true). pose proof (bound false). lia.
Qed.

Theorem lower k D n H
    (validity:forall j l,j<k -> l<k -> j<>l -> Forall (valid k) (pairs k j l))
    (one:forall j l,j<k -> l<k -> j<>l -> SidePack.one H (pairs k j l))
    (limit:forall x,ManyAllowed.allowed k x ->
      losses (base k 0 1) x (pairs k 0 1)+losses (base k 1 0) x (pairs k 1 0)<=2) :
  2<=k -> c k<=D -> Phases.two 1 k D n H -> amount 1 k+3<=n.
Proof.
  intros many deep (xs & ys & read & _ & room & ok).
  destruct (le_dec n (amount 1 k+2)) as [sharp|enough];[|lia].
  pose proof (@ManyAllowed.first k D n xs ys read many deep sharp
    (fun rs=>proj1 (room rs)) ok) as good.
  apply (@charge k D H n (fun v=>depth v<=D) xs ys read (ManyAllowed.allowed k)
    (fun b=>if b then base k 0 1 else base k 1 0)
    (fun b=>if b then pairs k 0 1 else pairs k 1 0)
    deep (fun v e=>Nat.eq_le_incl _ _ e) room ok good).
  - intros [];apply count;lia.
  - intros [];apply validity;lia.
  - intros [];apply one;lia.
  - exact limit.
Qed.

Print Assumptions ready.
Print Assumptions count.
Print Assumptions charge.
Print Assumptions lower.
