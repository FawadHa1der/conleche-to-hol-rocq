(** Transplant just the new ordinary declarations, even if the old
    executable table and the receiving model have different names.
    The local typing obligations must be checked in the receiving model. *)
From Stdlib Require Import List Sorting.Permutation Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  PatternConfluence EnvDeclTheory Declarations.
From Joint Require Import PureMoreTransport PrefixMatchReplay PrefixMatchRead Elimination ErasedRank.
From Joint Require CallReader LimitGate.
From Bridge Require Chronology.
From Grove Require Import SelectorPull SelectorMore SelectorPublic SelectorGate
  SelectorReplay SelectorLocal.
From Canopy Require Cases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition names ds := map decl_name ds.
Definition disjoint E ds := forall n,In n (names ds) -> venv_constants E n=None.

Lemma fresh f env rs out : check_declarations f env rs=Accept out ->
  exists ds,out=ds++env /\ length ds=length rs /\
    Forall (fun d=>width d=plain) ds /\ NoDup (names ds) /\
    (forall n,In n (names ds) -> find_decl n env=None).
Proof.
  induction rs as [|r rs ih] in env|-*.
  - injection 1 as <-. exists []. split;[reflexivity|]. split;[reflexivity|].
    split;[constructor|]. split;[constructor|]. intros n [].
  - cbn [check_declarations]. intro run. apply Chronology.bind_ok in run as (next&add&run).
    destruct (one add) as (d&->&wd).
    destruct (@Chronology.admission f env r _ add) as (e&eq&missing&_). injection eq as ->.
    destruct (ih _ run) as (ds&->&size&all&nd&old).
    assert (apart:forall n,In n (names ds) -> n<>decl_name e /\ find_decl n env=None).
    { intros n m. specialize (old n m). cbn [find_decl] in old.
      destruct (name_eqb n (decl_name e)) eqn:s;[discriminate|].
      split;[intro same;rewrite same,name_eqb_refl in s;discriminate|exact old]. }
    exists (ds++[e]). rewrite <-app_assoc,length_app,size. split;[reflexivity|].
    split;[cbn;lia|]. split;[apply Forall_app;auto|].
    unfold names. rewrite map_app. split.
    + apply NoDup_app;[exact nd|repeat constructor;cbn;tauto|].
      intros n m [eq|[]]. exact (proj1 (apart n m) (eq_sym eq)).
    + intros n mem. apply in_app_iff in mem as [m|[<-|[]]];[exact (proj2 (apart _ m))|exact missing].
Qed.

Lemma signature d v : read_plain d=Some v ->
  exists c,constants v=[Build_VConstVal c (decl_name d)].
Proof.
  unfold read_plain,LimitGate.signature.
  destruct (CallReader.read (decl_params d) 0 (decl_type d));[|discriminate].
  destruct (decl_kind_of d);destruct (decl_value d) as [body|];try discriminate;
    try (destruct (CallReader.read (decl_params d) 0 body);[|discriminate]);
    injection 1 as <-;eexists;reflexivity.
Qed.

Lemma effect d v E F : read_plain d=Some v -> install E v=Some F ->
  venv_constants E (decl_name d)=None /\
  forall n,venv_constants F n=None <-> n<>decl_name d /\ venv_constants E n=None.
Proof.
  intros read ok. destruct (signature read) as [c eq].
  unfold install in ok. rewrite eq in ok.
  cbn [venv_add_const_vals vcv_name vcv_const] in ok. unfold venv_add_const in ok.
  destruct (venv_constants E (decl_name d)) eqn:free;[discriminate|].
  injection ok as <-. split;[reflexivity|]. intro n. rewrite raw_constants. cbn [venv_constants].
  destruct (name_eqb n (decl_name d)) eqn:s.
  - apply name_eqb_eq in s. intuition congruence.
  - assert (n<>decl_name d) by (intro same;rewrite same,name_eqb_refl in s;discriminate).
    tauto.
Qed.

Lemma domain E ds ts F : Forall (fun d=>width d=plain) ds ->
  scan ds=Some ts -> build E ts=Some F ->
  disjoint E ds /\ forall n,venv_constants F n=None <->
    ~In n (names ds) /\ venv_constants E n=None.
Proof.
  induction 1 as [|d ds wd rest ih] in ts,F|-*.
  - injection 1 as <-. injection 1 as <-. unfold disjoint,names. cbn. tauto.
  - change (width d=plain) in wd. cbn [scan]. rewrite wd.
    destruct (read_plain d) as [v|] eqn:r;[|discriminate].
    destruct (scan ds) as [xs|] eqn:p;[|discriminate].
    injection 1 as <-. cbn [build]. destruct (build E xs) as [A|] eqn:part;[|discriminate].
    intro ok. destruct (ih _ _ eq_refl part) as [prior gone].
    destruct (effect r ok) as [free new]. apply gone in free. split.
    + intros n [<-|m];[tauto|exact (prior _ m)].
    + intro n. rewrite new,gone. change (names (d::ds)) with (decl_name d::names ds).
      cbn [In]. intuition congruence.
Qed.

Lemma rebuild E ds ts : Forall (fun d=>width d=plain) ds ->
  scan ds=Some ts -> NoDup (names ds) ->
  (disjoint E ds <-> exists F,build E ts=Some F).
Proof.
  intros all read nd. split;[|intros (F&ok);exact (proj1 (domain all read ok))].
  induction all as [|d ds wd rest ih] in ts,read,nd|-*.
  - injection read as <-. intro. now exists E.
  - change (width d=plain) in wd. cbn [scan] in read. rewrite wd in read.
    destruct (read_plain d) as [v|] eqn:r;[|discriminate].
    destruct (scan ds) as [xs|] eqn:p;[|discriminate].
    injection read as <-. inversion nd as [|a l distinct unique];subst.
    intro free. destruct (ih xs eq_refl unique (fun n m=>free n (or_intror m))) as (A&ok).
    assert (gone:venv_constants A (decl_name d)=None).
    { apply (proj2 (domain rest p ok)). exact (conj distinct (free _ (or_introl eq_refl))). }
    cbn [build]. rewrite ok. exact (@fresh_install d v A r gone).
Qed.

Section Accepted.
Context {f:nat} {env:environment} {rs:list input_decl} {out:environment}
  (run:check_declarations f env rs=Accept out).
Let ds:=firstn (length rs) out.

Theorem exact E ts : scan ds=Some ts ->
  ((exists F,extends E ts F) <-> disjoint E ds /\ obligations E ts).
Proof.
  unfold ds. destruct (fresh run) as (xs&->&n&ws&nd&_).
  rewrite <-n,select_new. intro read.
  pose proof (proj1 (decoded ws read)) as known.
  split.
  - intros (F&ext). pose proof (relative ext) as built.
    exact (conj (proj1 (domain ws read built)) (proj1 (local known built) ext)).
  - intros [apart valid]. destruct (proj1 (rebuild E ws read nd) apart) as (F&built).
    exists F. exact (proj2 (local known built) valid).
Qed.

Theorem transfer E W v ts : vlevel_wf W v ->
  venv_add_induct venv_empty (Elim.decl W v)=Some E -> scan ds=Some ts ->
  disjoint E ds -> obligations E ts ->
  exists F,build E ts=Some F /\ stable E F v /\ Cases.regime F (negb (safe_target W v)).
Proof.
  intros w add read apart typed.
  destruct (proj2 (exact E read) (conj apart typed)) as [F ext].
  pose proof (suffix w add ext) as ok.
  exists F. exact (conj (relative ext) (conj ok (Cases.installed w add ok))).
Qed.
End Accepted.

Print Assumptions fresh.
Print Assumptions signature.
Print Assumptions effect.
Print Assumptions domain.
Print Assumptions rebuild.
Print Assumptions exact.
Print Assumptions transfer.
