(** A computable description of the presently constructed flat/own model
    domain along the actual source fold. This is an analysis predicate;
    the declaration checker and its acceptance behavior are unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail
  SourceOwnTargets SourcePins SourceCheckDecl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatScope.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Definition own(ms:list TargetMajor):bool:=forallb(fun m=>isSome(majorMember m))ms.
Lemma own_sound:forall ms,own ms=true->SourceOwnTargets.Own ms.
Proof.
  intros ms h;apply Forall_forall;intros m hm;unfold own in h;apply forallb_forall with(x:=m)in h;[|exact hm].
  destruct(majorMember m)as[t|];[exists t;reflexivity|discriminate].
Qed.
Definition declaration ops env d:bool:=match d with
  |DeclInd block np=>match SourcePins.basisPinHit block with
    |Some _=>true
    |None=>match InductiveBlocks.blockShape np block with
      |None=>true
      |Some raw=>match checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)with
        |inl _=>true|inr q=>nestKindsFlat(passKinds q)&&own(passClasses q)end end end
  |_=>true end.
Theorem general:forall ops env block np raw q,
  declaration ops env(DeclInd block np)=true->SourcePins.basisPinHit block=None->
  InductiveBlocks.blockShape np block=Some raw->checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q->
  nestKindsFlat(passKinds q)=true /\SourceOwnTargets.Own(passClasses q).
Proof.
  intros ops env block np raw q hd hn hs hp;unfold declaration in hd;rewrite hn,hs,hp in hd.
  apply andb_true_iff in hd as[hflat hown];split;[exact hflat|exact(own_sound _ hown)].
Qed.
Fixpoint trace mode ops pins env ds:bool:=match ds with
  |[]=>true
  |d::rest=>declaration ops env d&&match SourceCheckDecl.check mode ops pins env d with
    |inl _=>true|inr next=>trace mode ops pins next rest end end.
Theorem cons:forall mode ops pins env d ds next,
  trace mode ops pins env(d::ds)=true->SourceCheckDecl.check mode ops pins env d=ret next->
  declaration ops env d=true /\trace mode ops pins next ds=true.
Proof. intros;cbn[trace]in H;rewrite H0 in H;apply andb_true_iff;exact H. Qed.
End SourceFlatScope.
Print Assumptions SourceFlatScope.general.
