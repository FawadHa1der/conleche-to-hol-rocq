(** Admission at one fuel determines the exact public threshold at
    all fuels. Every compatible graph has the same threshold. The
    deterministic minimum selected by the search stays unchanged. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import ComposeData PickTable AppendPickCore.
From Joint Require ComposeAdmit AppendPickBatch AppendPickAdmit PickBatch PickRead AutoPriorOrder AutoPrior.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation attempt := AppendPickBatch.run.
Local Abbreviation price := ComposeAdmit.limit.

Lemma agree f g env rs out :
  check_declarations f env rs=Accept out -> check_declarations g env rs=Accept out ->
  forall names a,attempt f names a env rs=attempt g names a env rs.
Proof.
  intros checked other names a.
  destruct (attempt f names a env rs) as [result|] eqn:left.
  - apply AppendPickBatch.public in left as [shape yes]. rewrite checked in yes.
    injection yes as <-. symmetry. apply AppendPickBatch.public. auto.
  - destruct (attempt g names a env rs) as [result|] eqn:right;[|reflexivity].
    apply AppendPickBatch.public in right as [shape _].
    rewrite (proj2 (@AppendPickBatch.public f names a env rs out) (conj shape checked)) in left.
    discriminate.
Qed.

Lemma scan_eq f g env rs a :
  (forall names,attempt f names a env rs=attempt g names a env rs) ->
  AutoPrior.scan f env rs a=AutoPrior.scan g env rs a.
Proof.
  intro pointwise.
  assert (each:forall rows,AutoPriorOrder.first (fun ns=>attempt f ns a env rs) rows =
    AutoPriorOrder.first (fun ns=>attempt g ns a env rs) rows).
  { induction rows as [|ns rows ih];[reflexivity|].
    cbn [AutoPriorOrder.first]. now rewrite pointwise,ih. }
  unfold AutoPrior.scan. generalize (length (AutoPriorOrder.keys env)).
  intro n. induction n as [|n ih].
  - apply each.
  - cbn [AutoPriorOrder.shortest]. now rewrite ih,each.
Qed.

Theorem stable f g env rs out :
  check_declarations f env rs=Accept out -> check_declarations g env rs=Accept out ->
  AutoPrior.auto f env rs=AutoPrior.auto g env rs.
Proof.
  intros left right. unfold AutoPrior.auto. destruct (PickBatch.hint rs) as [a|];[|reflexivity].
  rewrite (@scan_eq f g env rs a);[reflexivity|].
  intro ns. exact (@agree f g env rs out left right ns a).
Qed.

Definition profile env rs out p :=
  forall g result, check_declarations g env rs=Accept result <-> p<=g /\ result=out.

Lemma identical env rs out p q : profile env rs out p -> profile env rs out q -> p=q.
Proof.
  intros a b. apply Nat.le_antisymm.
  - exact (proj1 (proj1 (a q out) (proj2 (b q out) (conj (le_n _) eq_refl)))).
  - exact (proj1 (proj1 (b p out) (proj2 (a p out) (conj (le_n _) eq_refl)))).
Qed.

Theorem threshold f ns a env old more out :
  length (more++old)=length ns -> Forall (below (length ns)) more ->
  PickRead.accept (firstn (length old) ns) a env=Some old ->
  check_declarations f env (requests ns a old more)=Accept out ->
  profile env (requests ns a old more) out (price a more).
Proof.
  intros len small start yes.
  pose proof (fun g result=>@AppendPickAdmit.public ns a env old more g result len small start) as law.
  apply law in yes as (sep & clear & plain & valid & fuel & ->).
  intros g result. rewrite law. tauto.
Qed.

Lemma zero ns a old more : price a more=0 <-> requests ns a old more=[].
Proof.
  destruct more as [|w xs];[split;reflexivity|].
  cbn [ComposeAdmit.limit requests]. pose proof (ComposeAdmit.two a w).
  split;[lia|]. intro same. apply app_eq_nil in same as [_ eq]. discriminate.
Qed.

Theorem all_fuels f env rs names a out :
  AutoPrior.auto f env rs=Some (names,a,out) ->
  exists p,p<=f /\ (p=0 <-> rs=[]) /\ profile env rs out p /\
    (forall g,AutoPrior.auto g env rs=if p<=?g then Some (names,a,out) else None) /\
    forall ns b old more,length (more++old)=length ns -> Forall (below (length ns)) more ->
      PickRead.accept (firstn (length old) ns) b env=Some old ->
      rs=requests ns b old more -> price b more=p.
Proof.
  intro found. pose proof (AutoPrior.sound found) as step.
  apply AppendPickBatch.public in step as [form checked].
  assert (exists p,(p=0 <-> rs=[]) /\ profile env rs out p).
  { destruct form as (ns & old & more & -> & start & len & bound & ->).
    exists (price a more). split;[apply zero|].
    exact (@threshold f ns a env old more out len bound start checked). }
  destruct H as [p [empty spec]].
  exists p. split;[exact (proj1 (proj1 (spec _ _) checked))|].
  split;[exact empty|]. split;[exact spec|]. split.
  - intro g. destruct (Nat.leb_spec p g) as [ok|low].
    + rewrite <-(@stable f g env rs out checked (proj2 (spec g out) (conj ok eq_refl))).
      exact found.
    + destruct (AutoPrior.auto g env rs) as [[[ns b] output]|] eqn:trial;[|reflexivity].
      apply AutoPrior.sound,AppendPickBatch.public in trial as [_ hit].
      apply spec in hit. lia.
  - intros ns b old more len small start ->.
    exact (identical (@threshold f ns b env old more out len small start checked) spec).
Qed.

Print Assumptions agree.
Print Assumptions scan_eq.
Print Assumptions stable.
Print Assumptions identical.
Print Assumptions threshold.
Print Assumptions zero.
Print Assumptions all_fuels.
