(** Any source-dependent budget for the guarded head rewrite gives
    the same feasible expansion counts. Charge each translated and
    stripped row, allowing stopped paths. The witnessing tables do
    not expose beta redexes at the relevant position. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData PrefixMatchAlias ComposeTable.
From Joint Require ComposePublic.
From Count Require Limits.
From Live Require Needed Boundaries.
From Peel Require Hidden Lookup Strip.
From Slots Require Import Implement.
From Slots Require Envelope.
From Zeta Require Import Enumerate JointTest.
From Forty Require JointPrice.
From Zeta Require Trade Ternary.
From Beta Require Batch.
From Relay Require Rewrite.
From BinaryCost Require Price.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition source (limit:Rewrite.budget) k n c xs :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    Envelope.operands (Rewrite.table limit env)<=c /\
    narrow k n (Rewrite.table limit env) /\ queries (Rewrite.table limit env) xs.

Lemma unchanged limit a gs :
  Rewrite.table limit (Hidden.rows a gs)=Hidden.rows a gs.
Proof.
  unfold Rewrite.table. induction gs as [|w gs ih];[reflexivity|].
  cbn [Hidden.rows map]. rewrite ih. f_equal.
  cbn [Rewrite.convert Hidden.item Hidden.tagged entry exposed Rewrite.reduce].
  unfold Rewrite.reduce. destruct (limit (EMData (calls w (EBVar 0)))) as [|[|l]];destruct w;reflexivity.
Qed.

Theorem public limit k n c xs : (forall d,In d xs -> 0<d) ->
  (source limit k n c xs <-> run k n c xs=true).
Proof.
  intro pos. split.
  - intros (f & rs & env & ok & budget & [size width] & asks).
    destruct (@JointTest.compile _ _ width) as (gs & good & len & cost & cap & cover).
    apply bounded. exists gs. split;[assumption|]. split;[exact (Nat.le_trans _ _ _ cost budget)|].
    split;[rewrite len;unfold Strip.erase;now rewrite length_map|]. split;[assumption|].
    intros d want. destruct (asks d want) as (x & ds & r & hit & eq).
    specialize (cover x). rewrite (@Needed.spelled _ _ _ _
      (Lookup.chronological (@Rewrite.admitted limit _ _ _ ok)) hit),eq in cover.
    destruct cover as [zero|mem];[pose proof (pos d want);lia|assumption].
  - intro yes. apply typed_run in yes as (gs & good & budget & [size width] & all).
    exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
    rewrite unchanged. split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|].
    split;[now rewrite Envelope.charge|]. split;[|now apply reads].
    split;[now rewrite Hidden.size|now apply widths].
Qed.

Theorem binary limit n c :
  source limit 2 n c targets <-> 26<=S n /\ 45<=c.
Proof. rewrite (@public limit _ _ _ _ Boundaries.positive),<-typed_run. apply Price.joint. Qed.

Theorem forty limit k n :
  source limit k n 40 targets <-> Trade.region k n.
Proof. rewrite (@public limit _ _ _ _ Boundaries.positive),<-typed_run. apply Trade.optimal. Qed.

Lemma unary_bound gs : wide 1 gs -> forall d,In d (scores gs) ->
  d<=length gs /\ d<=S (expense gs).
Proof.
  induction 1 as [|w gs lim cap ih];[intros d []|].
  intros d hit. rewrite spent. cbn [length]. cbn [scores] in hit.
  apply in_app_or in hit as [mem|[<-|[]]].
  - specialize (ih _ mem). lia.
  - destruct w as [|i [|j w]];cbn [pay length] in *;try lia.
    destruct (lt_dec i (length (scores gs))) as [lt|bad].
    + specialize (ih _ (nth_In (scores gs) 0 lt)). lia.
    + rewrite nth_overflow by lia. lia.
Qed.

Fixpoint ladder (n:nat) : graph :=
  match n with 0=>[[]] | S m=>[m]::ladder m end.

Lemma chain n :
  valid (ladder n) /\ wide 1 (ladder n) /\ expense (ladder n)=n /\
  length (ladder n)=S n /\ nth n (scores (ladder n)) 0=S n /\
  forall d,0<d -> d<=S n -> In d (scores (ladder n)).
Proof.
  induction n as [|n (ok & cap & fee & len & top & all)].
  - split;[split;constructor|]. split;[repeat constructor|].
    split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
    intros d pos lo. left. change (1=d). lia.
  - cbn [ladder]. split.
    + split;[constructor;[rewrite len;lia|constructor]|assumption].
    + split;[constructor;[reflexivity|assumption]|].
      rewrite spent,fee. cbn [length scores pay]. rewrite len,top,Nat.add_0_r.
      split;[reflexivity|]. split;[reflexivity|]. split.
      * rewrite app_nth2,scores_length,len,Nat.sub_diag by (rewrite scores_length;lia). reflexivity.
      * intros d pos lo. apply in_or_app. destruct (le_dec d (S n));[left;auto|right;left;lia].
Qed.

Theorem unary n c xs :
  capped 1 n c xs <-> forall d,In d xs -> 0<d /\ d<=S n /\ d<=S c.
Proof.
  split.
  - intros (gs & ok & cost & [size cap] & sites) d want.
    apply (@scores_iff _ _ ok) in sites. specialize (sites d want).
    pose proof (@unary_bound gs cap d sites). split;[|lia].
    clear -sites. induction gs;[contradiction|].
    cbn [scores] in sites. apply in_app_or in sites as [old|[<-|[]]];[auto|lia].
  - intro small. destruct (chain (Nat.min n c)) as (ok & cap & fee & len & top & all).
    exists (ladder (Nat.min n c)). split;[assumption|]. split;[lia|].
    split;[split;[lia|assumption]|]. apply (@scores_iff _ _ ok).
    intros d hit. specialize (small d hit). apply all;lia.
Qed.

Lemma top n c :
  capped 1 n c targets <-> eager_whnf_rounds<=S n /\ eager_whnf_rounds<=S c.
Proof.
  rewrite unary. split;[intro ok;exact (proj2 (ok _ (or_introl eq_refl)))|].
  intro room. intros d hit. split;[now apply Boundaries.positive|].
  pose proof Limits.normal_cost. pose proof Limits.eager_cost.
  destruct hit as [<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Theorem single limit n c :
  source limit 1 n c targets <-> eager_whnf_rounds<=S n /\ eager_whnf_rounds<=S c.
Proof. rewrite (@public limit _ _ _ _ Boundaries.positive),<-typed_run. apply top. Qed.

Print Assumptions unchanged.
Print Assumptions public.
Print Assumptions binary.
Print Assumptions forty.
Print Assumptions unary_bound.
Print Assumptions chain.
Print Assumptions unary.
Print Assumptions top.
Print Assumptions single.

Lemma nullary gs : wide 0 gs -> forall d,In d (scores gs) -> d=1.
Proof.
  induction 1 as [|u gs cap _ ih];[intros d []|].
  destruct u as [|i u];[|cbn [length] in cap;lia]. cbn [scores pay].
  intros d hit. apply in_app_or in hit as [old|[<-|[]]];auto.
Qed.

Definition affordable k c :=
  match k with
  | 0=>False
  | 1=>eager_whnf_rounds<=S c
  | 2=>45<=c
  | _=>40<=c
  end.

Theorem minimum k c :
  (exists n,capped k n c targets) <-> affordable k c.
Proof.
  destruct k as [|[|[|k]]];cbn [affordable].
  - split;[|contradiction]. intros [n (gs & ok & _ & [_ width] & all)].
    apply (@scores_iff _ _ ok) in all.
    pose proof (@nullary gs width eager_whnf_rounds (all _ (or_introl eq_refl))).
    pose proof Limits.eager_cost. lia.
  - split;[intros [n hit];apply top in hit;tauto|].
    intro room. exists c. apply top. auto.
  - split;[intros [n hit];apply Price.joint in hit;tauto|].
    intro room. exists 25. apply Price.joint. auto.
  - split.
    + intros [n (gs & ok & cost & _ & all)]. apply (@scores_iff _ _ ok) in all.
      exact (Nat.le_trans _ _ _ (@JointPrice.lower _ ok all) cost).
    + intro room. exists 19. apply Ternary.twenty;lia.
Qed.

Theorem spectrum limit k c :
  ((exists n,source limit k n c targets) <-> affordable k c) /\
  ((exists n,Trade.typed_let k n c targets) <-> affordable k c).
Proof.
  rewrite <-minimum. split;split;intros [n hit];exists n.
  - rewrite typed_run. now apply (@public limit k n c targets Boundaries.positive).
  - rewrite (@public limit k n c targets Boundaries.positive). now apply typed_run.
  - now apply Trade.translate.
  - now apply Trade.translate.
Qed.

Print Assumptions nullary.
Print Assumptions minimum.
Print Assumptions spectrum.
