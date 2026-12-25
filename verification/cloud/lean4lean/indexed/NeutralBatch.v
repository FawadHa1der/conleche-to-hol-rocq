(** Exact public admission and scope of a batch containing either
    kind of row. The initial names are selected from a mixed table.
    Only requests are charged, every first visible prior row is kept. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable AppendPickCore NeutralRead NeutralAdmit.
From Joint Require PickAdmit AfterRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint limit a (more:rows) :=
  match more with []=>0 | o::xs=>Nat.max (fee a o) (limit a xs) end.
Section Batch.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (old:rows).
Fixpoint requests (more:rows) :=
  match more with
  | []=>[]
  | o::xs=>requests xs++[ask ns a (length (xs++old)) o]
  end.
Fixpoint install (more:rows) :=
  match more with
  | []=>env
  | o::xs=>put ns a (length (xs++old)) o::install xs
  end.
Fixpoint ordered (more:rows) :=
  match more with
  | []=>True
  | o::xs=>bound (length (xs++old)) o /\ ordered xs
  end.

Lemma title i o : decl_name (put ns a i o)=at_name ns i.
Proof. destruct o;reflexivity. Qed.
Lemma clear more n : find_decl n (install more)=None -> find_decl n env=None.
Proof.
  induction more as [|o xs ih];[trivial|].
  cbn [install find_decl]. destruct (name_eqb _ _);[discriminate|exact ih].
Qed.

Lemma gates more f out : check_declarations f env (requests more)=Accept out ->
  out=install more /\ clear_at ns env (length old) (length (more++old)) /\
  range ns (length old) (length (more++old)) PickAdmit.ordinary.
Proof.
  induction more as [|o xs ih] in out|-*.
  - intro ok. injection ok as <-. split;[reflexivity|]. cbn [List.app]. split;intros i le lt;lia.
  - cbn [requests]. rewrite AfterRun.snoc. intros [mid [prev next]].
    destruct (ih mid prev) as [-> [clear' free]].
    apply NeutralAdmit.guard in next as [allowed [new ->]].
    split;[reflexivity|]. cbn [List.app length].
    split;intros i le lt;destruct (Nat.eq_dec i (length (xs++old))) as [->|ne].
    + exact (clear new).
    + apply clear';lia.
    + assumption.
    + apply free;lia.
Qed.

Lemma persistence more f out n d : check_declarations f env (requests more)=Accept out ->
  find_decl n env=Some d -> find_decl n out=Some d.
Proof.
  induction more as [|o xs ih] in out|-*.
  - intro ok. now injection ok as <-.
  - cbn [requests]. rewrite AfterRun.snoc. intros [mid [prev next]] hit.
    apply NeutralAdmit.guard in next as [_ [new ->]]. specialize (ih mid prev hit).
    cbn [find_decl]. rewrite title.
    destruct (name_eqb _ _) eqn:e;[|assumption]. apply name_eqb_eq in e. congruence.
Qed.

Lemma extend gs tail o : separate ns -> length gs<length ns ->
  visible ns a tail gs -> bound (length gs) o ->
  visible ns a (put ns a (length gs) o::tail) (o::gs).
Proof.
  intros sep lt seen ok. split.
  - remember (length gs) as m. assert (le:length gs<=m) by lia. clear Heqm ok.
    induction gs as [|u xs ih];[exact I|]. destruct seen as [prior current].
    cbn [length] in le. split;[apply ih;auto;lia|].
    destruct u;cbn [known find_decl];rewrite title,PickTable.distinct by (try assumption;lia);exact current.
  - destruct o;cbn [known find_decl];rewrite title,name_eqb_refl;[split;[exact ok|reflexivity]|reflexivity].
Qed.

Lemma after more : separate ns -> ready ns a env old -> length (more++old)<=length ns ->
  ordered more -> ready ns a (install more) (more++old).
Proof.
  intros sep start. induction more as [|o xs ih];[now intros|].
  cbn [List.app length]. intros len [ok good]. destruct (ih ltac:(lia) good) as [seen free].
  split;[now apply extend|].
  intros i le lt. cbn [length] in le. cbn [install find_decl].
  rewrite title,PickTable.distinct by (try assumption;lia). apply free;lia.
Qed.

Theorem prefix_public more f out :
  separate ns -> range ns (length old) (length ns) PickAdmit.ordinary ->
  ready ns a env old -> length (more++old)<=length ns -> Forall (bound (length ns)) more ->
  (check_declarations f env (requests more)=Accept out <->
  ordered more /\ limit a more<=f /\ out=install more).
Proof.
  intros sep allowed start len bounded. revert out. induction bounded as [|o xs small _ ih];intro out.
  - split;[intro eq;injection eq as <-;split;[exact I|split;[apply Nat.le_0_l|reflexivity]]|].
    intros [_ [_ ->]]. reflexivity.
  - cbn [List.app length] in len. cbn [requests ordered limit install].
    rewrite AfterRun.snoc,Nat.max_lub_iff.
    pose proof (allowed (length (xs++old)) ltac:(rewrite length_app;lia) len) as free.
    assert (last:ordered xs ->
      (admit f (install xs) (ask ns a (length (xs++old)) o)=Accept out <->
       bound (length (xs++old)) o /\ fee a o<=f /\ out=put ns a (length (xs++old)) o::install xs)).
    { intro good. exact (@one ns a (xs++old) _ (@after xs sep start ltac:(lia) good) free o f out len small). }
    split.
    + intros [mid [prev next]]. apply (ih ltac:(lia)) in prev as [ok [room ->]].
      apply (last ok) in next. tauto.
    + intros [[hit ok] [[le room] eq]]. exists (install xs).
      rewrite (ih ltac:(lia)),(last ok). auto.
Qed.

Theorem public more f out : separate ns -> visible ns a env old ->
  length (more++old)=length ns -> Forall (bound (length ns)) more ->
  (check_declarations f env (requests more)=Accept out <->
   clear_at ns env (length old) (length ns) /\
   range ns (length old) (length ns) PickAdmit.ordinary /\
   ordered more /\ limit a more<=f /\ out=install more).
Proof.
  intros sep vis len bounded. split.
  - intro ok. destruct (@gates more f out ok) as [_ [fresh free]].
    rewrite len in fresh,free. split;[assumption|]. split;[assumption|].
    exact (proj1 (@prefix_public more f out sep free (conj vis fresh) ltac:(lia) bounded) ok).
  - intros [fresh [free rest]].
    exact (proj2 (@prefix_public more f out sep free (conj vis fresh) ltac:(lia) bounded) rest).
Qed.

Theorem selected more f out : separate ns -> visible ns a env old ->
  length (more++old)=length ns -> Forall (bound (length ns)) more ->
  check_declarations f env (requests more)=Accept out ->
  accept ns a out=Some (more++old).
Proof.
  intros sep vis len bounded yes.
  apply (@public more f out sep vis len bounded) in yes as [fresh [_ [ok [_ ->]]]].
  apply slice. split;[assumption|]. split;[assumption|].
  exact (proj1 (@after more sep (conj vis fresh) ltac:(lia) ok)).
Qed.
End Batch.

Print Assumptions title.
Print Assumptions clear.
Print Assumptions gates.
Print Assumptions persistence.
Print Assumptions extend.
Print Assumptions after.
Print Assumptions prefix_public.
Print Assumptions public.
Print Assumptions selected.
