(** Every block member remains present in its installed skeleton, so a
    newly returned table has a constant in the same worker result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts SourceIndex SourceInstallSkel SourceSkelPush SourceSkelAppend
 CachedState CachedYields CachedBlockTail CachedSkelBlock CachedTableOrigins CachedBlockTableOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBlockMemberSlots.
Import SourceInstallSkel CachedTableOrigins.
Module B:=InductiveBlocks.
Lemma inds_keep ms sk n:In n(map skelName sk)->In n(map skelName(blockIndSkels ms sk)).
Proof.
 intro Member;assert(Split:blockIndSkels ms sk=blockIndSkels ms[]++sk)by exact(SourceSkelAppend.inds ms[]sk).
 rewrite Split,map_app;apply in_or_app;right;exact Member.
Qed.
Lemma ctors_keep np ms sk n:In n(map skelName sk)->In n(map skelName(blockCtorSkels np ms sk)).
Proof.
 intro Member;assert(Split:blockCtorSkels np ms sk=blockCtorSkels np ms[]++sk)by exact(SourceSkelAppend.ctors np ms[]sk).
 rewrite Split,map_app;apply in_or_app;right;exact Member.
Qed.
Lemma recs_keep p rs i sk n:In n(map skelName sk)->In n(map skelName(blockRecSkels p i rs sk)).
Proof.
 intro Member;assert(Split:blockRecSkels p i rs sk=blockRecSkels p i rs[]++sk)by exact(SourceSkelAppend.recs p rs i[]sk).
 rewrite Split,map_app;apply in_or_app;right;exact Member.
Qed.
Lemma inds_members ms:forall sk n,In n(map(fun m=>cv_name(B.ms_cvT m))ms)->In n(map skelName(blockIndSkels ms sk)).
Proof.
 induction ms;intros sk n Member;[contradiction|].
 cbn[map]in Member;cbn[blockIndSkels];destruct Member as[<-|Member].
 - apply inds_keep;left;reflexivity.
 - apply IHms;exact Member.
Qed.
Theorem shape p sk n:In n(B.memberNames p)->In n(map skelName(shapeSkels p sk)).
Proof. intro Member;unfold shapeSkels;apply recs_keep,ctors_keep,inds_members;exact Member. Qed.
Theorem block mode fuel fe raw parts:tabs fe=[]->
 CachedYields.Yields(CachedBlockTail.checkBlock mode fuel fe raw parts)
 (fun next=>forall t,In t(tabs next)->In(pt_structName t)(map ci_name(consts next))).
Proof.
 intros Empty s next post Run t Member.
 destruct(CachedBlockTableOrigins.block mode fuel fe raw parts s next post Run t Member)as[Old|Own].
 - rewrite Empty in Old;contradiction.
 - pose proof(CachedSkelBlock.check mode fuel fe raw parts s next post Run)as Skels.
   apply(f_equal(map skelName))in Skels;unfold SourceSkelPush.skels,envSkels in Skels;rewrite SourceSkelAppend.names in Skels.
   unfold consts;rewrite Skels;apply shape;exact Own.
Qed.
End SourceBlockMemberSlots.
Print Assumptions SourceBlockMemberSlots.block.
