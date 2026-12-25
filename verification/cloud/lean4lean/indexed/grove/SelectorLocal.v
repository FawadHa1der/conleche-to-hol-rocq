(** The remaining obligations are local. A name check and the construction
    of the next environment are automatic for successful readable batches. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  PatternConfluence EnvDeclTheory Declarations.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge MotiveDeclHistory PullTrace.
From Joint Require CallReader LimitGate.
From Grove Require Import SelectorMore SelectorPublic SelectorGate SelectorReplay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition recognized d :=
  match d with VDAxiom _ | VDDef _ | VDOpaque _ => True | _ => False end.
Definition obligation A d :=
  match d with
  | VDAxiom cv => VConstantWF A (vcv_const cv)
  | VDDef v | VDOpaque v => VDefValWF A v
  | _ => False
  end.

Fixpoint build (E:VEnv) (ds:list VDecl) : option VEnv :=
  match ds with
  | [] => Some E
  | d::tail => match build E tail with Some A => install A d | None => None end
  end.

Fixpoint obligations E ds :=
  match ds with
  | [] => True
  | d::tail => obligations E tail /\ (forall A,build E tail=Some A -> obligation A d)
  end.

Lemma readable e d : read_plain e=Some d -> recognized d.
Proof.
  unfold read_plain. destruct (LimitGate.signature e);[|discriminate].
  destruct (decl_kind_of e),(decl_value e);try discriminate;
    try (destruct (CallReader.read (decl_params e) 0 e0);[|discriminate]);
    injection 1 as <-;exact I.
Qed.

Lemma decoded ds : Forall (fun d=>width d=plain) ds ->
  forall ts,scan ds=Some ts -> Forall recognized ts /\ length ts=length ds.
Proof.
  intros ws. induction ws as [|d ds wd ws ih];intros ts p.
  - injection p as <-. split;[constructor|reflexivity].
  - change (width d=plain) in wd. cbn [scan] in p. rewrite wd in p.
    destruct (read_plain d) as [v|] eqn:rv;[|discriminate].
    destruct (scan ds) as [vs|];[|discriminate]. injection p as <-.
    destruct (ih vs eq_refl) as [ok n].
    split;[constructor;[exact (readable rv)|exact ok]|cbn;lia].
Qed.

Lemma append tr E : replay tr=Some E -> forall ds,replay (ds++tr)=build E ds.
Proof.
  intros eq ds. induction ds as [|d ds ih];[exact eq|].
  cbn [app replay build]. now rewrite ih.
Qed.

Lemma relative E ds F : extends E ds F -> build E ds=Some F.
Proof. induction 1;[reflexivity|]. cbn [build]. rewrite IHextends. now apply step. Qed.

Lemma row A d F : recognized d -> install A d=Some F ->
  (obligation A d <-> VDeclWF A d F /\ EquationsOK A d).
Proof.
  intros ok installed. split.
  - destruct d;try contradiction;unfold install in installed;
      cbn [constants equations venv_add_const_vals] in installed;
      (destruct (venv_add_const _ _ _) as [B|] eqn:put;[|discriminate]);
      injection installed as <-;intro typed;split;try exact I.
    + exact (@VDeclWF_axiom _ _ _ typed put).
    + exact (@VDeclWF_def _ _ _ typed put).
    + exact (@VDeclWF_opaque _ _ _ typed put).
  - intros [h _]. destruct h;try contradiction;assumption.
Qed.

Lemma local E ds F : Forall recognized ds -> build E ds=Some F ->
  (extends E ds F <-> obligations E ds).
Proof.
  induction 1 as [|d ds ok rest ih] in F|-*;intro b.
  - injection b as <-. split;[intro;exact I|intro;exact (SelectorMore.start E)].
  - cbn [build] in b. destruct (build E ds) as [A|] eqn:a;[|discriminate].
    split.
    + intro ext. inversion ext as [|d' A' F' ds' prior typed eq];subst.
      pose proof (relative prior). assert (A'=A) by congruence. subst A'.
      split;[exact (proj1 (ih A eq_refl) prior)|].
      intros B b'. rewrite a in b'. injection b' as <-.
      exact (proj2 (row ok b) (conj typed eq)).
    + intros [prior valid]. destruct (proj1 (row ok b) (valid A a)) as [typed eq].
      exact (more (proj2 (ih A eq_refl) prior) typed eq).
Qed.

Print Assumptions readable.
Print Assumptions decoded.
Print Assumptions append.
Print Assumptions relative.
Print Assumptions row.
Print Assumptions local.

Section Accepted.
Context {f:nat} {env:environment} {tr:list VDecl} {E:VEnv}
  {rs:list input_decl} {out:environment}
  (old:certified env tr E) (run:check_declarations f env rs=Accept out).
Let fresh := firstn (length rs) out.

(** Every fresh row has an actual installation step, before assuming a
    single new declarative judgment. This rules out vacuous premises in
    the definition of obligations. *)
Theorem residual extra : scan fresh=Some extra ->
  length extra=length rs /\ scan out=Some (extra++tr) /\
  exists F,build E extra=Some F /\ rebuild out=Some F /\ corresponds out F /\
    (certifiable out <-> obligations E extra).
Proof.
  unfold fresh. intros p. destruct (rows run) as (ds&shape&n&ws).
  rewrite shape,<-n,select_new in p.
  destruct (decoded ws p) as [recognizedRows count].
  assert (read:scan out=Some (extra++tr)).
  { rewrite shape,(split_scan (parsed old) ws),p. reflexivity. }
  destruct (SelectorReplay.structural (proj1 (recover old)) run read)
    as (F&built&matches).
  assert (b:build E extra=Some F).
  { unfold rebuild in built. rewrite read,(append (reconstruct (history old))) in built.
    exact built. }
  split;[lia|]. split;[exact read|]. exists F.
  split;[exact b|]. split;[exact built|]. split;[exact matches|].
  rewrite <- (local recognizedRows b). split.
  - intros (ts&A&state). destruct (proj1 (SelectorGate.exact old run ts A) state)
      as (es&scanNew&_&ext). rewrite shape,<-n,select_new,p in scanNew.
    injection scanNew as <-. pose proof (relative ext). assert (A=F) by congruence.
    now subst A.
  - intro ext. exists (extra++tr),F. apply (SelectorGate.exact old run).
    exists extra. split;[now rewrite shape,<-n,select_new|auto].
Qed.

Theorem local_iff :
  certifiable out <-> exists extra,scan fresh=Some extra /\ obligations E extra.
Proof.
  split.
  - intro cert. destruct (proj1 (proj2 (SelectorGate.batch old run)) (realize cert))
      as (extra&F&p&_).
    destruct (residual p) as (_&_&A&_&_&_&iff).
    exists extra. exact (conj p (proj1 iff cert)).
  - intros (extra&p&checks). destruct (residual p) as (_&_&A&_&_&_&iff).
    exact (proj2 iff checks).
Qed.
End Accepted.

Print Assumptions residual.
Print Assumptions local_iff.
