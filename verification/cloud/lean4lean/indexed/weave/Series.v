(** A finite table of independent labelled lambda bodies, in lookup
    order. Public admission processes the rows in reverse. The
    freshness condition for reserved names belongs to admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias
  PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory SeedTower.
From Joint Require AfterRun BottomEntry BottomAdmit BottomHistory BottomCheck
  SpineInfer DLeafSimple.
From Least Require Domain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Record item:=make {key:name; dom:tree; cod:tree; rhs:tm tree}.
Definition row i:=entry exposed (key i) [] (paint (arr (dom i) (cod i)))
  (Domain.value (dom i) (rhs i)).
Definition input i:=submit exposed (key i) [] (paint (arr (dom i) (cod i)))
  (Domain.value (dom i) (rhs i)).
Definition rows:=map row.
Definition names:=map key.
Definition free i:=name_mem (key i) reserved_names=false.
Definition valid i:=typed (DLeafSimple.compatible bit) [dom i] (rhs i) (cod i).
Fixpoint inputs (ds:list item):=
  match ds with []=>[] | i::tail=>inputs tail++[input i] end.
Fixpoint bill (ds:list item):=
  match ds with []=>0 | i::tail=>Nat.max (Domain.bill (dom i) (cod i) (rhs i)) (bill tail) end.
Definition edge i:=SpineInfer.link (key i) (dom i) (cod i).
Definition path:=map edge.

Inductive route (a:tree):list item->tree->Prop :=
| ready:route a [] a
| pass i ds:route a ds (dom i)->route a (i::ds) (cod i).

Definition charge ds G x d:=Nat.max (bill ds) (BottomCheck.price (SpineInfer.cost (path ds) G x) d).
Definition executes ds G x d f:=
  exists e,check_declarations f [] (inputs ds)=Accept e /\
    check f e [] (ctx G) (SpineInfer.term (path ds) x) (paint d)=Accept tt.

Lemma absent n ds : find_decl n (rows ds)=None <-> ~In n (names ds).
Proof.
  induction ds as [|i ds ih];[now split|].
  change ((if name_eqb n (key i) then Some (row i) else find_decl n (rows ds))=None <->
    ~(key i=n \/ In n (names ds))).
  destruct (name_eqb n (key i)) eqn:hit.
  - apply name_eqb_eq in hit. split; [discriminate|intro h;exfalso;apply h;left;symmetry;assumption].
  - assert (ne:key i<>n) by (intro eq;rewrite eq,name_eqb_refl in hit;discriminate).
    tauto.
Qed.

Lemma installed ds : NoDup (names ds) ->
  forall i,In i ds -> find_decl (key i) (rows ds)=Some (row i).
Proof.
  induction ds as [|j ds ih];[intros _ i []|]. intro nd. apply NoDup_cons_iff in nd as [fresh ok].
  intros i [<-|mem].
  - change ((if name_eqb (key j) (key j) then Some (row j) else find_decl (key j) (rows ds))=Some (row j)).
    now rewrite name_eqb_refl.
  - change ((if name_eqb (key i) (key j) then Some (row j) else find_decl (key i) (rows ds))=Some (row i)).
    destruct (name_eqb (key i) (key j)) eqn:hit;[|exact (ih ok i mem)].
    exfalso. apply fresh. apply name_eqb_eq in hit. rewrite <-hit. apply in_map. exact mem.
Qed.

Lemma extend ds i f out :
  admit f (rows ds) (input i)=Accept out <->
    free i /\ ~In (key i) (names ds) /\ valid i /\
    Domain.bill (dom i) (cod i) (rhs i)<=f /\ out=rows (i::ds).
Proof.
  unfold input,Domain.value. rewrite <-BottomView.lambda.
  pose proof (@BottomEntry.accepted (rows ds) (key i) exposed (Arrows.lam (dom i) (rhs i))
    (arr (dom i) (cod i)) f out) as step.
  unfold BottomAdmit.input,BottomAdmit.add in step.
  rewrite step,absent,Domain.inside. unfold free,valid,Domain.bill.
  change (rows (i::ds)) with (row i::rows ds).
  unfold row,Domain.value. rewrite <-BottomView.lambda.
  change (BottomAdmit.cost exposed) with (BottomAdmit.budget exposed).
  intuition discriminate.
Qed.

Lemma pieces ds : chunks (rows ds).
Proof. induction ds;[apply nil_ok|now apply constant_ok]. Qed.

Theorem public ds f out : check_declarations f [] (inputs ds)=Accept out <->
  NoDup (names ds) /\ Forall free ds /\ Forall valid ds /\ bill ds<=f /\ out=rows ds.
Proof.
  induction ds as [|i ds ih] in out|-*.
  - change (Accept (rows [])=Accept out <-> NoDup (@nil name) /\ Forall free [] /\ Forall valid [] /\ 0<=f /\ out=[]).
    split;[intro h; injection h as eq;subst out; repeat split; try constructor; lia |intros (_&_&_&_&->);reflexivity].
  - cbn [inputs bill]. rewrite AfterRun.snoc,Nat.max_lub_iff.
    unfold names at 1. cbn [map]. rewrite NoDup_cons_iff,!Forall_cons_iff. fold (names ds).
    split.
    + intros (e&prior&last). apply ih in prior as (nd&fr&ok&room&->). apply extend in last. tauto.
    + intros ok. exists (rows ds). rewrite ih,extend. tauto.
Qed.

Theorem cert ds : certifiable (rows ds) <-> NoDup (names ds) /\ Forall valid ds.
Proof.
  induction ds as [|i ds ih].
  - split;[intro;split;constructor|intro;exists [],venv_empty;exact PrefixMatchBridge.start].
  - change (certifiable (row i::rows ds) <-> NoDup (key i::names ds) /\ Forall valid (i::ds)).
    unfold row,Domain.value. rewrite <-BottomView.lambda.
    rewrite NoDup_cons_iff,Forall_cons_iff.
    pose proof (@BottomHistory.certified_exact (rows ds) (key i) exposed
      (Arrows.lam (dom i) (rhs i)) (arr (dom i) (cod i)) (pieces ds)) as step.
    unfold BottomAdmit.add in step. rewrite step,ih,absent,Domain.inside.
    unfold valid. intuition discriminate.
Qed.

Theorem realized ds : realizable (rows ds) <-> NoDup (names ds) /\ Forall valid ds.
Proof. rewrite <-(BottomHistory.validation (pieces ds)). apply cert. Qed.

Lemma found ds ws : NoDup (names ds) -> incl ws ds ->
  Forall (SpineInfer.found (rows ds)) (path ws).
Proof.
  intros ok subset. unfold path. rewrite Forall_map, Forall_forall.
  intros i mem. exists exposed,(Domain.value (dom i) (rhs i)). exact (@installed ds ok i (subset _ mem)).
Qed.

Print Assumptions absent.
Print Assumptions installed.
Print Assumptions extend.
Print Assumptions pieces.
Print Assumptions public.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions found.
