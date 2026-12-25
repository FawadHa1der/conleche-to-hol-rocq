(** The projected graph preserves a count. Its new identity site
    has its own certified result. It need not give the old result. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf SeedTower
  ComposeData ComposeTable ArrowMachine.
From Joint Require ComposePublic ComposeMax ComposeOpt ComposeImage ComposeSwitch
  ComposeEquation ComposeCert.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Chronology Double.
From Count Require Typed.
From Peel Require Strip Lookup Hidden Admission Family Cert Mask.
From Slots Require Compile Peak Policy Extrema.
From Slots Require Import Implement.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition operands env := Compile.calls (Strip.erase env).
Definition cost env (w:list name):=length env+operands env+length w.

Lemma charge a gs : operands (Hidden.rows a gs)=expense gs.
Proof. unfold operands. rewrite Hidden.recover. apply Compile.concrete. Qed.

Lemma bill a gs v : cost (Hidden.rows a gs) (map index v)=size gs+length v.
Proof. unfold cost. rewrite charge,Hidden.size,length_map,amount. reflexivity. Qed.

Definition realizes gs v d := exists path,
  length path=d /\ forall b,let env:=Hidden.rows (D b) gs in
  Double.arity env 0 /\ decide (Strip.erase env) (map index v)=Some (path,[]) /\
  Family.site b gs v (ComposePublic.charge b gs v) /\
  (exists tr E, Cert.reader env tr E /\
    VHasType E 0 [] (ComposeCert.invoke v (Typed.identity b)) (A (D b)) /\
    ComposeEquation.trace (D b) gs E [] d (ComposeCert.invoke v (Typed.identity b)) (Typed.identity b)) /\
  (forall mode f, whnf_method (checker_mode mode f env []) empty_context
    (calls v (body (ident b)))=
    if (Mask.fee d<=?f) && (d<?whnf_round_limit mode)
    then Accept (body (ident b)) else Decline OutOfFuel).

Theorem realize gs v : valid gs -> below (length gs) v -> realizes gs v (pay (scores gs) v).
Proof.
  intros good vis. destruct (@Policy.graph_path gs v good vis) as (ds & len & run).
  exists ds. split;[assumption|]. intro b. cbv zeta.
  split;[apply Hidden.hidden|]. split;[apply run|]. split.
  - unfold Family.site. rewrite Admission.site. auto.
  - split.
    + destruct (@Typed.semantics b gs v good vis) as (tr & E & state & typed & trace).
      exists tr,E. split;[apply Cert.transfer;exact state|auto].
    + intros mode f. rewrite <-Policy.external,<-len.
      exact (@Mask.evaluate _ _ _ _ _ mode f (run (D b))).
Qed.

Section Source.
Variables (f:nat) (rs:list input_decl) (env:environment) (w ds r:list name).
Hypothesis ok:check_declarations f [] rs=Accept env.
Hypothesis got:decide (Strip.erase env) w=Some (ds,r).

Theorem project : exists gs v,length gs=length env /\ expense gs<=operands env /\
    length v<=length w /\ pay (scores gs) v=length ds /\ realizes gs v (length ds).
Proof.
  destruct (@Compile.project_valid _ _ _ _ (@Lookup.admitted _ _ _ ok) got)
    as (gs & v & size & total & len & good & vis & eq).
  unfold Strip.erase in size. rewrite length_map in size.
  exists gs,v. split;[assumption|]. split;[assumption|]. split;[assumption|].
  split;[assumption|]. rewrite <-eq. now apply realize.
Qed.

Theorem bound : length ds<=length w*Peak.peak (operands env).
Proof.
  destruct project as (gs & v & _ & paid & len & <- & _).
  eapply Nat.le_trans;[exact (@Extrema.budget gs v _ paid)|]. now apply Nat.mul_le_mono_r.
Qed.

Theorem combined n : cost env w<=n -> length ds<=ComposeOpt.peak n.
Proof.
  unfold cost. intro room. destruct project as (gs & v & size & paid & len & <- & _).
  apply ComposeMax.bounded. rewrite amount. lia.
Qed.
End Source.

Theorem best c n : exists gs v,expense gs=c /\ length v=n /\ realizes gs v (n*Peak.peak c).
Proof.
  destruct (Extrema.reach c) as (gs & j & ok & lt & cost & _ & score).
  exists gs,(repeat j n). split;[assumption|]. split;[apply repeat_length|].
  cbn [pay] in score. rewrite Nat.add_0_r in score.
  rewrite <-score,<-ComposeMax.copies. apply realize;[assumption|].
  apply Forall_forall. intros i mem. apply repeat_spec in mem. now subst.
Qed.

Theorem optimum n : exists gs v,size gs+length v=n /\ realizes gs v (ComposeOpt.peak n).
Proof.
  destruct (ComposeMax.optimal n) as (gs & v & ok & vis & _ & _ & room & price).
  exists gs,v. split;[assumption|]. rewrite <-price. now apply realize.
Qed.

Print Assumptions charge.
Print Assumptions bill.
Print Assumptions realize.
Print Assumptions project.
Print Assumptions bound.
Print Assumptions combined.
Print Assumptions best.
Print Assumptions optimum.
