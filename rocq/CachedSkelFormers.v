(** The cached former pass retains names and changes only the read sort
    of its block shape. This is independent of core success assumptions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceInstallSkel SourceSkelPush
 CachedState CachedBlockOps CachedBlockInstall CachedYields.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelFormers.
Import CachedState CachedBlockOps CachedBlockInstall CachedYields SourceInstallSkel.
Module B:=InductiveBlocks.
Lemma sum_tele ops fe cv n cv0:cv_name cv0=cv_name cv->
 Yields(checkSumTele ops fe cv n cv0)(fun q=>cv_name(fst q)=cv_name cv).
Proof.
 intro Names;unfold checkSumTele.
 destruct(B.stripPis n(cv_type cv0))as[[ds e]|];[destruct e|];
 try(apply pure;exact Names);
 apply bind;intro q;apply bind;intro;apply pure;reflexivity.
Qed.
Lemma tele ops fe np ms:Yields(checkBlockTele ops fe np ms)(fun q=>cv_name(fst q)=cv_name(B.ms_cvT ms)).
Proof.
 unfold checkBlockTele;apply bind;intro.
 eapply bind_using;[apply sum_tele;reflexivity|intros q Names].
 apply bind;intros[ds e];cbn[snd];destruct e;try apply failure.
 apply bind;intro;apply pure;exact Names.
Qed.
Lemma teles ops fe np members:Yields(checkBlockTeles ops fe np members)
 (fun qs=>map(fun q=>cv_name(fst q))qs=map(fun ms=>cv_name(B.ms_cvT ms))members).
Proof.
 induction members as[|ms members IH];cbn[checkBlockTeles].
 - apply pure;reflexivity.
 - eapply bind_using;[apply tele|intros q Name].
   eapply bind_using;[exact IH|intros qs Names];apply pure;cbn[map];congruence.
Qed.
Definition Shape fe p rec(q:SourceIndex.Indexed*(list ConstantVal*B.BlockShape)):=
 exists s,snd(snd q)=B.withSort p s /\
 map cv_name(fst(snd q))=B.memberNames p /\
 fst q=consBlockInds(snd(snd q))rec(fst(snd q))0 fe.
Theorem checked ops fe p rec:Yields(checkBlockInds ops fe p rec)(Shape fe p rec).
Proof.
 unfold checkBlockInds;destruct(B.bs_members p)as[|ms members]eqn:Members;[apply failure|].
 eapply bind_using;[apply tele|intros[cv s]Name].
 eapply bind_using;[apply teles|intros qs Names].
 apply bind;intro;apply pure;exists s;split;[reflexivity|split;[|reflexivity]].
 cbn[fst snd]in Name|-*;unfold B.memberNames;rewrite Members;cbn[map].
 rewrite map_map,Name,Names;reflexivity.
Qed.
Lemma conses p rec cvs:forall i fe members,
 map cv_name cvs=map(fun ms=>cv_name(B.ms_cvT ms))members->
 SourceSkelPush.skels(consBlockInds p rec cvs i fe)=blockIndSkels members(SourceSkelPush.skels fe).
Proof.
 induction cvs as[|cv cvs IH];intros i fe[|ms members]Names;try discriminate;[reflexivity|].
 cbn[map]in Names;injection Names;intros Rest Name.
 cbn[consBlockInds blockIndSkels];rewrite IH with(members:=members)by exact Rest.
 rewrite SourceSkelPush.push;cbn[ciSkel];rewrite Name;reflexivity.
Qed.
Theorem skeleton ops fe p rec:Yields(checkBlockInds ops fe p rec)
 (fun q=>SourceSkelPush.skels(fst q)=blockIndSkels(B.bs_members p)(SourceSkelPush.skels fe) /\
 exists s,snd(snd q)=B.withSort p s /\ length(fst(snd q))=length(B.bs_members p)).
Proof.
 eapply mono;[apply checked|intros[next[cvs shape]][s[Sort[Names Push]]]].
 cbn[fst snd]in *;split.
 - rewrite Push;apply conses;exact Names.
 - exists s;split;[exact Sort|].
   apply(f_equal(@length Name))in Names;unfold B.memberNames in Names;rewrite !length_map in Names;exact Names.
Qed.
End CachedSkelFormers.
Print Assumptions CachedSkelFormers.skeleton.
