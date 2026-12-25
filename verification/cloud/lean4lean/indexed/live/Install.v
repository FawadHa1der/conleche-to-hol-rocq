(** A circuit compiles to one graph with the same fan-out bound.
    Zero costs need no calls. Every nonzero cost is represented by
    a single in-range name. The unused rows for an exact size budget
    are identities, which also work at arity zero. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadDecide.
From Joint Require ComposeAdmit ComposeData ComposeTable.
From Joint Require Import SeedTower.
From Bridge Require Import CostTable.
From Bridge Require Double.
From Count Require Generate.
From Live Require Import Gates.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition ready k (gs:ComposeData.graph) :=
  ComposeData.valid gs /\ Forall (fun w=>length w<=k) gs.

Lemma pad k t m : circuit k t -> length t<=m ->
  exists p,circuit k p /\ length p=m /\ incl t p.
Proof.
  intros ch le. induction le as [|m le (p & good & size & sub)].
  - exists t. auto using incl_refl.
  - exists (S (total [])::p). split.
    + apply gate;[assumption|apply Nat.le_0_l|apply incl_nil_l].
    + split;[cbn [length];congruence|now apply incl_tl].
Qed.

Lemma arguments gs xs : (forall x,In x xs -> Generate.represents gs (S x)) ->
  exists w,ComposeData.below (length gs) w /\ length w<=length xs /\
    plan (table (Generate.env_of gs)) (map index w)=(N.of_nat (total xs),[]).
Proof.
  induction xs as [|x xs ih];intro all.
  - exists []. split;[constructor|auto].
  - destruct (all x (or_introl eq_refl)) as (d & u & eq & small & short & price).
    injection eq as <-.
    destruct (ih (fun y i=>all y (or_intror i))) as (v & ok & len & cost).
    exists (u++v). split;[now apply Forall_app|]. split.
    + rewrite length_app. cbn [length]. lia.
    + rewrite map_app,CostTable.append,price,cost.
      change (total (x::xs)) with (x+total xs). now rewrite Nat2N.inj_add.
Qed.

Lemma row k gs w d : ready k gs -> ComposeData.below (length gs) w ->
  length w<=k -> plan (table (Generate.env_of gs)) (map index w)=(N.of_nat d,[]) ->
  ready k (w::gs) /\ Generate.represents (w::gs) (S (S d)).
Proof.
  intros [valid narrow] bounded cap price. split.
  - split;[now split|now constructor].
  - exists (S d),[length gs]. split;[reflexivity|].
    split;[constructor;[cbn [length];lia|constructor]|]. split;[auto|].
    cbn [map plan]. unfold Generate.env_of. cbn [ComposeTable.table table lookup].
    change (decl_name (ComposeTable.node Double.base (length gs) w)) with (index (length gs)).
    rewrite name_eqb_refl,(@Double.front _ _ _ (name_eqb_refl _)).
    unfold charge. fold (Generate.env_of gs). rewrite price.
    cbn [bump fst snd]. now rewrite N.add_0_r,Nat2N.inj_succ.
Qed.

Theorem compile k t : circuit k t ->
  exists gs,ready k gs /\ S (length gs)=length t /\
    forall d,In d t -> Generate.represents gs (S d).
Proof.
  induction 1 as [|t xs ch (gs & ok & size & reps) len sub].
  - exists []. split;[split;constructor|]. split;[reflexivity|].
    intros d [<-|[]]. exists 0,[]. split;[reflexivity|]. split;[constructor|].
    split;[cbn;lia|reflexivity].
  - destruct (@arguments gs xs (fun x i=>reps x (sub x i))) as (w & vis & cap & cost).
    destruct (@row k gs w (total xs) ok vis ltac:(lia) cost) as [good top].
    exists (w::gs). split;[assumption|]. split;[cbn [length];congruence|].
    intros d [<-|mem];[exact top|now apply Generate.keep,reps].
Qed.

Lemma accept k gs : ready k gs ->
  check_declarations 3 [] (ComposeTable.inputs Double.base gs)=Accept (Generate.env_of gs).
Proof.
  intros [ok _]. apply ComposeAdmit.public. split;[exact ok|]. split;[|reflexivity].
  clear ok. induction gs as [|w gs ih];[apply Nat.le_0_l|].
  cbn [ComposeAdmit.limit]. apply Nat.max_lub;[|exact ih].
  destruct w;vm_compute;lia.
Qed.

Lemma width k gs : ready k gs -> Double.arity (Generate.env_of gs) k.
Proof.
  intros [_ narrow]. induction narrow as [|w gs len _ ih];intros n u hit;[discriminate|].
  unfold Generate.env_of in hit. cbn [ComposeTable.table] in hit.
  set (d:=ComposeTable.node Double.base (length gs) w) in *.
  change (read (d::ComposeTable.table Double.base gs) n=Some (Forward u)) in hit.
  destruct (name_eqb n (decl_name d)) eqn:eq.
  - assert (same:read (d::ComposeTable.table Double.base gs) n=read [d] n).
    { unfold read. cbn [find_decl]. now rewrite eq. }
    rewrite same in hit. unfold d in hit.
    rewrite (@Double.front n (length gs) w eq) in hit.
    injection hit as <-. now rewrite length_map.
  - apply (ih n). unfold read in hit. cbn [find_decl] in hit. now rewrite eq in hit.
Qed.

Lemma positive k gs d : ready k gs -> Generate.represents gs (S d) -> 0<d ->
  exists j ds,j<length gs /\ decide (Generate.env_of gs) [index j]=Some (ds,[]) /\ length ds=d.
Proof.
  intros good (i & w & eq & small & len & cost) pos. injection eq as <-.
  destruct w as [|j [|y u]].
  - change ((0%N,@nil name)=(N.of_nat d,[])) in cost. injection cost as zero. lia.
  - destruct (@CostTable.public 3 _ _ [index j] (accept good)) as (ds & r & hit & price).
    cbn [map] in cost. rewrite cost in price. injection price as cnt done.
    exists j,ds. split;[exact (Forall_inv small)|]. split;[subst r;exact hit|lia].
  - cbn [length] in len. lia.
Qed.

Lemma query k gs d : ready k gs -> Generate.represents gs (S d) ->
  exists x ds r,decide (Generate.env_of gs) [x]=Some (ds,r) /\ length ds=d /\ (0<d -> r=[]).
Proof.
  intros ok rep. destruct d as [|d].
  - assert (none:read (Generate.env_of gs) (index (length gs))=Some Absent).
    { unfold read,Generate.env_of. rewrite ComposeTable.fresh by lia. reflexivity. }
    exists (index (length gs)),[],[index (length gs)]. split.
    + unfold decide. destruct (length (keys _));cbn [nest walk];now rewrite none.
    + split;[reflexivity|lia].
  - destruct (@positive k gs (S d) ok rep ltac:(lia)) as (j & ds & _ & hit & size).
    exists (index j),ds,[]. auto.
Qed.

Theorem generate k n P : fits k n P ->
  exists gs,ready k gs /\ length gs=n /\
    check_declarations 3 [] (ComposeTable.inputs Double.base gs)=Accept (Generate.env_of gs) /\
    Double.arity (Generate.env_of gs) k /\ forall d,P d -> Generate.represents gs (S d).
Proof.
  intros (t & ch & len & all).
  destruct (@pad k t (S n) ch len) as (p & valid & size & sub).
  destruct (compile valid) as (gs & good & eq & reps).
  exists gs. split;[assumption|]. split;[lia|].
  split;[exact (accept good)|]. split;[exact (width good)|].
  intros d i. apply reps,sub,all,i.
Qed.

Print Assumptions pad.
Print Assumptions arguments.
Print Assumptions row.
Print Assumptions compile.
Print Assumptions accept.
Print Assumptions width.
Print Assumptions positive.
Print Assumptions query.
Print Assumptions generate.
