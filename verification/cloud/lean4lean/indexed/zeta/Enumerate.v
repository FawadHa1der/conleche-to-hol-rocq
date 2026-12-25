(** Decide simultaneous singleton prices with three independent
    budgets. A state records completed prices, the sum of the
    unfinished word, and its length. Each transition spends one
    reference. It can leave the word pending or finish a new row.
    Unused budget may remain in a discarded pending word.

    Empty words cost nothing and all produce 1. We keep one such
    row initially. The row budget n permits n further rows. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition state := (list nat*nat*nat)%type.
Definition edit k n (bank:list nat) p l x : list state :=
  (bank,x+p,S l)::
  if (S l<=?k) && (length bank<=?n)
  then [(S (x+p)::bank,0,0)] else [].
Definition next k n (s:state) :=
  let '(bank,p,l):=s in flat_map (edit k n bank p l) bank.
Fixpoint frontier k n c :=
  match c with
  | 0=>[([1],0,0)]
  | S b=>flat_map (next k n) (frontier k n b)
  end.

Definition wide k (gs:graph) := Forall (fun w:word=>length w<=k) gs.
Definition decoded k n c (s:state) :=
  let '(bank,p,l):=s in
  exists gs w,valid gs /\ wide k gs /\ length gs=length bank /\ length gs<=S n /\
    expense gs+l=c /\ incl bank (scores gs) /\
    below (length gs) w /\ length w=l /\ pay (scores gs) w=p.

Lemma spent w gs : expense (w::gs)=length w+expense gs.
Proof. reflexivity. Qed.

Lemma sound k n c s : In s (frontier k n c) -> decoded k n c s.
Proof.
  induction c as [|c ih] in s|-*.
  - intros [<-|[]]. exists [[]],[].
    split;[split;[constructor|exact I]|].
    split;[constructor;[apply Nat.le_0_l|constructor]|].
    split;[reflexivity|]. split;[cbn [length];lia|].
    split;[reflexivity|]. split;[apply incl_refl|]. split;[constructor|auto].
  - cbn [frontier]. intros hit.
    apply in_flat_map in hit as ([[bank p] l] & old & step).
    destruct (ih _ old) as (gs & w & ok & width & len & count & bill & all & vis & size & price).
    apply in_flat_map in step as (x & see & choice).
    apply all in see. apply In_nth with (d:=0) in see as (j & lt & got).
    rewrite scores_length in lt.
    assert (bounded:below (length gs) (j::w)) by now constructor.
    assert (paid:pay (scores gs) (j::w)=x+p) by (cbn [pay];now rewrite got,price).
    destruct choice as [<-|finish].
    + exists gs,(j::w). split;[assumption|]. split;[assumption|].
      split;[assumption|]. split;[assumption|]. split;[lia|].
      split;[assumption|]. split;[assumption|]. split;[cbn [length];lia|assumption].
    + destruct ((_<=?_) && (_<=?_)) eqn:room in finish;[|contradiction].
      apply andb_true_iff in room as [r b]. apply Nat.leb_le in r,b.
      destruct finish as [<-|[]]. exists ((j::w)::gs),[].
      split;[now split|]. split;[constructor;[cbn [length];lia|assumption]|].
      split;[cbn [length];lia|]. split;[cbn [length];lia|].
      split;[rewrite spent;cbn [length];lia|].
      split;[|split;[constructor|auto]].
      cbn [scores]. rewrite paid. intros d [<-|mem];apply in_or_app.
      * right;now left.
      * left;now apply all.
Qed.

Lemma push k n c bank p l x :
  In (bank,p,l) (frontier k n c) -> In x bank ->
  In (bank,x+p,S l) (frontier k n (S c)) /\
  (S l<=k -> length bank<=n -> In (S (x+p)::bank,0,0) (frontier k n (S c))).
Proof.
  intros prev got.
  assert (enter:forall s,In s (edit k n bank p l x) -> In s (frontier k n (S c))).
  { intros s choice. apply in_flat_map. exists (bank,p,l). split;[assumption|].
    apply in_flat_map. now exists x. }
  split;[apply enter;now left|]. intros one two. apply enter. right.
  rewrite (proj2 (Nat.leb_le _ _) one),(proj2 (Nat.leb_le _ _) two). now left.
Qed.

Lemma pending k n c bank ss w :
  In (bank,0,0) (frontier k n c) -> incl ss bank -> below (length ss) w ->
  In (bank,pay ss w,length w) (frontier k n (length w+c)).
Proof.
  intros start sub vis. induction vis as [|j w lt _ ih];[exact start|].
  exact (proj1 (@push k n _ _ _ _ _ ih (sub _ (nth_In _ _ lt)))).
Qed.

Lemma complete k n gs : valid gs -> wide k gs -> (length gs<=S n \/ expense gs<=n) ->
  exists bank,In (bank,0,0) (frontier k n (expense gs)) /\
    incl (scores gs) bank /\ In 1 bank /\ length bank<=S (expense gs) /\
    (gs<>[] -> length bank<=length gs).
Proof.
  induction gs as [|w gs ih].
  - intros _ _ _. exists [1]. split;[now left|]. split;[apply incl_nil_l|].
    split;[now left|]. split;[constructor|contradiction].
  - intros [vis ok] width room. apply Forall_cons_iff in width as [cap ws].
    rewrite spent in room. cbn [length] in room.
    destruct (ih ok ws ltac:(lia)) as (bank & ready & sub & unit & cost & rows).
    rewrite spent. cbn [scores].
    destruct w as [|j w].
    + exists bank. split;[assumption|]. split.
      * intros d member. apply in_app_or in member as [mem|[<-|[]]];[now apply sub|exact unit].
      * split;[assumption|]. split;[exact cost|].
        intros _. destruct gs;[exact cost|specialize (rows ltac:(discriminate));cbn [length] in *;lia].
    + apply Forall_cons_iff in vis as [lt rest].
      specialize (rows ltac:(intro eq;rewrite eq in lt;inversion lt)).
      rewrite <-scores_length in rest,lt.
      pose proof (@pending _ _ _ _ _ _ ready sub rest) as part.
      assert (got:In (nth j (scores gs) 0) bank) by (apply sub;now apply nth_In).
      cbn [length] in room,cap.
      pose proof (proj2 (@push _ _ _ _ _ _ _ part got) cap ltac:(lia)) as done.
      exists (S (pay (scores gs) (j::w))::bank). split;[exact done|].
      split.
      * intros d member. apply in_app_or in member as [mem|[<-|[]]];[right;now apply sub|now left].
      * split;[now right|]. split;[cbn [length];lia|]. intros _. cbn [length]. lia.
Qed.

Lemma pad k n c bank : In 1 bank -> In (bank,0,0) (frontier k n c) ->
  forall b,c<=b -> exists p l,In (bank,p,l) (frontier k n b).
Proof.
  intros unit start b le. induction le as [|b _ (p & l & ready)].
  - now exists 0,0.
  - exists (1+p),(S l). exact (proj1 (@push k n _ _ _ _ _ ready unit)).
Qed.

Definition contains xs (s:state) :=
  forallb (fun d=>existsb (Nat.eqb d) (fst (fst s))) xs.
Definition run k n c xs := existsb (contains xs) (frontier k n c).
Definition test c xs := run c c c xs.

Lemma covers xs bank p l : contains xs (bank,p,l)=true <-> incl xs bank.
Proof.
  unfold contains,incl. rewrite forallb_forall. split.
  - intros ok d mem. specialize (ok d mem).
    apply existsb_exists in ok as (x & hit & eq). apply Nat.eqb_eq in eq. now subst.
  - intros ok d mem. apply existsb_exists. exists d. split;[now apply ok|apply Nat.eqb_refl].
Qed.

Lemma accepts k n c xs gs :
  valid gs -> wide k gs -> (length gs<=S n \/ expense gs<=n) ->
  expense gs<=c -> incl xs (scores gs) -> run k n c xs=true.
Proof.
  intros ok width room cost targets.
  destruct (@complete k n gs ok width room) as (bank & ready & sub & unit & _).
  destruct (@pad k n _ _ unit ready c cost) as (p & l & hit).
  apply existsb_exists. exists (bank,p,l). split;[assumption|].
  apply covers. exact (incl_tran targets sub).
Qed.

Theorem bounded k n c xs :
  run k n c xs=true <->
  exists gs,valid gs /\ expense gs<=c /\ length gs<=S n /\
    Forall (fun w:word=>length w<=k) gs /\ incl xs (scores gs).
Proof.
  split.
  - intros yes. apply existsb_exists in yes as ([[bank p] l] & hit & cover).
    apply covers in cover.
    destruct (@sound k n c _ hit) as (gs & w & ok & width & _ & rows & cost & sub & _).
    exists gs. split;[assumption|]. split;[lia|]. split;[assumption|].
    split;[assumption|exact (incl_tran cover sub)].
  - intros (gs & ok & cost & rows & width & targets).
    exact (@accepts _ _ _ _ gs ok width (or_introl rows) cost targets).
Qed.

Theorem small c xs : test c xs=true ->
  exists gs,valid gs /\ expense gs<=c /\ length gs<=S c /\ incl xs (scores gs).
Proof.
  intros hit. apply bounded in hit as (gs & ok & cost & size & _ & all).
  exists gs. auto.
Qed.

Theorem exact c xs : test c xs=true <->
  exists gs,valid gs /\ expense gs<=c /\ incl xs (scores gs).
Proof.
  split.
  - intro hit. apply small in hit as (gs & ok & cost & _ & all). exists gs. auto.
  - intros (gs & ok & cost & all).
    refine (@accepts c c c xs gs ok _ (or_intror cost) cost all).
    eapply Forall_impl;[|exact (proj2 (@Implement.width gs ok))]. cbn. intros;lia.
Qed.

Print Assumptions spent.
Print Assumptions sound.
Print Assumptions push.
Print Assumptions pending.
Print Assumptions complete.
Print Assumptions pad.
Print Assumptions covers.
Print Assumptions accepts.
Print Assumptions bounded.
Print Assumptions small.
Print Assumptions exact.
