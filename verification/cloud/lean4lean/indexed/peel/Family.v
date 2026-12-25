(** The same finite graph and choice of register work at every
    arrow-tree annotation. The executable checker reads tagged
    syntax. The semantic certificate explicitly uses the new reader. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf SeedTower
  ComposeData ComposeTable.
From Joint Require ComposeAdmit ComposePublic ComposeCert ComposeEquation.
From Front Require Import HeadScan HeadDecide.
From Front Require HeadDecision.
From Bridge Require Double.
From Count Require Typed.
From Live Require Gates Uniform Boundaries.
From Peel Require Strip Hidden Mask Admission Cert.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition site b gs w f :=
  check_declarations f [] (Hidden.inputs (D b) gs)=Accept (Hidden.rows (D b) gs) /\
  check f (Hidden.rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt.

Theorem correspondence b gs w f :
  site b gs w f <->
  ComposePublic.charge b gs w<=f /\
  exists tr E,Cert.reader (Hidden.rows (D b) gs) tr E /\
    VHasType E 0 [] (ComposeCert.invoke w (VLam (A b) (VBVar 0))) (A (D b)).
Proof. unfold site. rewrite Admission.site,Cert.program. tauto. Qed.

Definition instance gs j ds d :=
  let w:=[j] in
  length ds=d /\ site (leaf 0) gs w 2 /\
  forall b,
    let e:=Hidden.rows (D b) gs in
    decide (Strip.erase e) [index j]=Some (ds,[]) /\
    (forall f,site b gs w f <-> ComposePublic.charge b gs w<=f) /\
    (exists tr E, Cert.reader e tr E /\
      VHasType E 0 [] (ComposeCert.invoke w (Typed.identity b)) (A (D b)) /\
      ComposeEquation.trace (D b) gs E [] d
        (ComposeCert.invoke w (Typed.identity b)) (Typed.identity b)) /\
    (forall mode fuel,whnf_method (checker_mode mode fuel e []) empty_context
      (calls w (body (ident b)))=
      if (Mask.fee d<=?fuel) && (d<?whnf_round_limit mode)
      then Accept (body (ident b)) else Decline OutOfFuel).

Definition together k n (P:nat->Prop) :=
  exists gs,length gs=n /\
    (forall b,let e:=Hidden.rows (D b) gs in
      Double.arity e 0 /\ Double.arity (Strip.erase e) k) /\
    check_declarations 2 [] (Hidden.inputs (D (leaf 0)) gs)=Accept (Hidden.rows (D (leaf 0)) gs) /\
    forall d,P d -> exists j ds,instance gs j ds d.

Lemma transfer k gs j ds d : Uniform.instance k gs j ds d -> instance gs j ds d.
Proof.
  intros (ok & lt & len & score & _ & every).
  assert (vis:below (length gs) [j]) by (constructor;[exact lt|constructor]).
  split;[exact len|]. split.
  - unfold site. rewrite Admission.site,ComposePublic.fixed. auto.
  - intro b. destruct (every b) as (_&route&(tr&E&state&typed&trace)&_).
    assert (hit:decide (Strip.erase (Hidden.rows (D b) gs)) [index j]=Some (ds,[]))
      by now rewrite Hidden.recover.
    split;[exact hit|]. split.
    + intro f. unfold site. rewrite Admission.site. tauto.
    + split.
      * exists tr,E. split;[apply Cert.transfer;exact state|auto].
      * intros mode f. rewrite <-len. exact (@Mask.evaluate _ _ _ _ b mode f hit).
Qed.

Theorem shared k n P :
  together k n P <-> (forall d,P d -> 0<d) /\ Gates.fits k n P.
Proof.
  split.
  - intros (gs & size & ar & batch & cover).
    pose proof (@ar (leaf 0)) as both. split.
    + intros d mem. destruct (cover d mem) as (j & ds & <- & _ & all).
      destruct (all (leaf 0)) as [hit _]. apply HeadDecision.finite_iff in hit as [route _].
      inversion route. cbn [length]. lia.
    + apply Mask.exact. exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
      split;[assumption|]. split;[now rewrite Hidden.size|]. split;[exact (proj1 both)|].
      split;[exact (proj2 both)|]. intros d mem.
      destruct (cover d mem) as (j&ds&len&_&all). exists (index j),ds,[].
      split;[exact (proj1 (all (leaf 0)))|assumption].
  - intro spec. apply Uniform.simultaneous in spec.
    destruct spec as (gs&size&ok&width&cover).
    exists gs. split;[assumption|]. split.
    + intro b. split;[apply Hidden.hidden|].
      rewrite Hidden.recover. intros n' u hit. apply width with (n:=n').
      rewrite Typed.erase in hit. rewrite Typed.erase. exact hit.
    + split.
      * apply Admission.public. now apply ComposeAdmit.public in ok.
      * intros d mem. destruct (cover d mem) as (j&ds&one).
        exists j,ds. exact (@transfer _ _ _ _ _ one).
Qed.

Corollary same k n P : together k n P <-> Uniform.uniformly k n P.
Proof. rewrite shared,Uniform.simultaneous. reflexivity. Qed.

Theorem binary n : together 2 n Boundaries.targets <-> 26<=n.
Proof. rewrite same. apply Boundaries.typed. Qed.

Print Assumptions correspondence.
Print Assumptions transfer.
Print Assumptions shared.
Print Assumptions same.
Print Assumptions binary.
