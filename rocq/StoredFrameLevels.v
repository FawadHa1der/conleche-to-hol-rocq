(** A reached frame's common level parameters are distinct even when
    some members have no constructors. Nonempty cases use the actual
    constructor-walk guard; fully empty cases use installed metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity FormerCheckFacts NestedPosDeriv NestedIndexSyntax NestedConstructorWalk
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredConstructorFacts StoredContainerCoverage StoredContainerGroup StoredGroupConstructors.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFrameLevels.
Import BlockInstallation BlockPositivity.
Section Levels.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem checked:forall ops hi us ds grp cs prog dep holes ts,
  StoredContainerGroup.Facts ctx datum hi us ds grp->
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs->
  NestedPositivity.PosD ops env ctx(NestedPositivity.ctors prog dep us ds(map fst grp)holes cs)ts->
  exists lps,NoDup lps/\length us=length lps/\
    (forall psi,length(StoredLfpDatum.params datum psi)=length ds)/\
    (forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps)/\
    forall cv nf,In(cv,nf)cs->cv_lparams cv=lps.
Proof.
  intros ops hi us ds grp cs prog dep holes ts group[entries container]collected walked.
  destruct grp as[|[head ty]rest];[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ group eq_refl)|].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group(head,ty)(or_introl eq_refl))as[m[bound name]].
  cbn[fst]in name;cbn[hd fst]in container.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)as[cv[caps[found raw]]].
  destruct(StoredConstructorFacts.block C M H env ctx datum readings metadata m bound cv caps(length ds)entries
    found ltac:(rewrite <-name;exact container))as[lps[common[count[levels cases]]]].
  assert(row_levels:forall ctor nf,In(ctor,nf)cs->cv_lparams ctor=lps).
  { intros ctor nf member.
    destruct(StoredGroupConstructors.origin C M H env ctx datum readings metadata hi us ds((head,ty)::rest)cs group collected ctor nf member)
      as[c[j[cb[jb stored]]]].
    destruct(StoredConstructorReading.common_levels C M H datum env c j ctor(length ds)nf stored m bound)
      as[other[info[entry equal]]].
    rewrite found in entry;inversion entry;subst other info;rewrite <-equal;exact levels. }
  assert(unique:NoDup lps).
  { destruct cases as[[ctors[headctors nonempty]]|unique];[|exact unique].
    destruct(StoredContainerCoverage.constructors env ctx datum metadata m bound)as[np[cts[headctors'[size named]]]].
    rewrite headctors in headctors';inversion headctors';subst np cts.
    assert(first:0<StoredLfpDatum.constructorCount datum m)by(rewrite <-size;destruct ctors;[contradiction|cbn;lia]).
    destruct(StoredGroupConstructors.selected C M H env ctx datum readings metadata hi us ds((head,ty)::rest)cs group collected m bound 0 first)
      as[ctor[nf[member stored]]].
    pose proof(NestedConstructorWalk.selected ops env ctx _ _ walked)as checked;cbn[NestedConstructorWalk.Rows]in checked.
    pose proof(proj1(checked ctor nf member))as nodup;rewrite(row_levels ctor nf member)in nodup;exact(FormerCheckFacts.name_nodup_true _ nodup). }
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group(head,ty)(or_introl eq_refl))as[ni run].
  destruct(NestedIndexSyntax.checked ctx hi(mkNestKey head us ds)ni ty run)as[other[info[s[entry[arity tail]]]]].
  cbn[keyName keyLevels]in entry,arity;rewrite lookup,name,found in entry;inversion entry;subst other info.
  rewrite levels in arity;exists lps;repeat split;assumption.
Qed.
End Levels.
End StoredFrameLevels.
Print Assumptions StoredFrameLevels.checked.
