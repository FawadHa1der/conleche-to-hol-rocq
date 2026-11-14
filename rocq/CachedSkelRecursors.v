(** Names and guarded positional metadata of the actual generated
    recursors, without any hypothesis about a core's returned value. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceInstallSkel SourceSkelPush CachedState CachedBlockOps CachedBlockRecCheck CachedBlockTail CachedYields.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelRecursors.
Import BlockPositivity CachedState CachedBlockOps CachedBlockRecCheck CachedYields SourceInstallSkel.
Module B:=InductiveBlocks.
Lemma one ops fe g k rc cv c:Yields(classRecTyOk ops fe g k rc cv c)
 (fun out=>cv_name out=cv_name(B.rs_cvR rc)).
Proof. unfold classRecTyOk;repeat(apply bind;intro);apply pure;reflexivity. Qed.
Lemma types ops fe g k rcs:forall cvs cs,Yields(classRecTysOk ops fe g k rcs cvs cs)
 (fun out=>map cv_name out=map(fun rc=>cv_name(B.rs_cvR rc))rcs /\ length out<=length cs).
Proof.
 induction rcs as[|rc rcs IH];intros[|cv cvs][|c cs];cbn[classRecTysOk];try(apply pure;split;[reflexivity|cbn[length];lia]);try apply failure.
 eapply bind_using;[apply one|intros x Name].
 eapply bind_using;[apply IH|intros xs[Names Length]];apply pure;split;cbn[map length];[congruence|lia].
Qed.
Lemma rules ops envT envR g recOf cvs:forall cs,
 Yields(classRecsRulesOk ops envT envR g recOf cvs cs)(fun out=>map fst out=firstn(length cs)cvs).
Proof.
 induction cvs as[|cv cvs IH];intros[|c cs];cbn[classRecsRulesOk];try(apply pure;reflexivity).
 apply bind;intro rhss;eapply bind_using;[apply IH|intros xs Names].
 apply pure;cbn[map length firstn fst];rewrite Names;reflexivity.
Qed.
Theorem generated so fe p nested params tbl rd ms cvs block:
 Yields(genRecCheck so fe p nested params tbl rd ms cvs block)
 (fun out=>map(fun q=>cv_name(fst q))out=map(fun rc=>cv_name(B.rs_cvR rc))(B.bs_recs p)).
Proof.
 unfold genRecCheck.
 do 9(apply bind;intro).
 eapply bind_using;[apply types|intros gens[Names Length]].
 apply bind;intro.
 eapply bind_using;[apply rules|intros out Returned].
 apply bind;intro;apply pure.
 rewrite <-map_map,Returned,firstn_all2 by exact Length;exact Names.
Qed.
Theorem pushes find p out:forall recs i fe,
 map(fun q=>cv_name(fst q))out=map(fun rc=>cv_name(B.rs_cvR rc))recs->
 SourceSkelPush.skels(CachedBlockTail.pushAll(CachedBlockTail.blockRecInfos find p i out)fe)=
 blockRecSkels p i recs(SourceSkelPush.skels fe).
Proof.
 induction out as[|[cv[m rhss]]out IH];intros[|rc recs]i fe Names;try discriminate;[reflexivity|].
 cbn[map fst]in Names;injection Names;intros Rest Name.
 cbn[CachedBlockTail.pushAll CachedBlockTail.blockRecInfos blockRecSkels].
 rewrite IH with(recs:=recs)by exact Rest;rewrite SourceSkelPush.push;cbn[ciSkel];rewrite Name;reflexivity.
Qed.
End CachedSkelRecursors.
Print Assumptions CachedSkelRecursors.generated.
Print Assumptions CachedSkelRecursors.pushes.
