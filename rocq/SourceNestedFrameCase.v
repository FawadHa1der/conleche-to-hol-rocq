(** Complete frame branch: the real constructor-walk guards determine
    common distinct universe names and parameter counts. The recursive
    telescope motive then yields the stored LFP comparison. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity SourceClaims CoreReduction CoreKnot NestedPosDeriv
  NestedMonoMotive NestedFrameMotive StoredFrameLevels SourceNestedFrameComparison.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFrameCase.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot.
Section Case.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx).
Local Abbreviation ops:=(opsAt mode fuel).
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem frame:forall prog us ds grp cs trees,
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs->
  (exists out,opInfer ops env(hiAt ctx(length prog))(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out)->
  let next:=rev(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp)++prog in
  NestedPositivity.PosD ops env ctx(NestedPositivity.ctors next(hiAt ctx(length prog)+length grp)us ds(map fst grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)cs)trees->
  NestedMonoMotive.Rows env model phi ops ctx next(hiAt ctx(length prog)+length grp)us ds(map fst grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)cs->
  NestedFrameMotive.Frame C M H env model phi ctx prog us ds grp.
Proof.
  intros prog us ds grp cs trees container collected head_run next deriv rows
    datum clause signature syntax readings metadata group vars depth bound frames known.
  destruct(StoredFrameLevels.checked C M H env ctx(em_cval model)datum syntax readings metadata lookup
    ops(hiAt ctx(length prog))us ds grp cs next(hiAt ctx(length prog)+length grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)trees group container collected deriv)
    as[lps[unique[arity[counts[common levels]]]]].
  exists lps;split;[exact unique|split;[exact arity|split;[exact counts|split;[exact common|]]]].
  apply(SourceNestedFrameComparison.compared C M H TupleExt TreeMeta env model phi mode fuel ctx datum
    clause signature syntax readings metadata lookup infer_calls defeq_calls eager_calls sort normal
    vars prog us ds grp cs lps depth ltac:(rewrite depth;exact group)container collected unique arity counts common levels
    bound frames known ltac:(rewrite depth;exact head_run)).
  rewrite depth;exact rows.
Qed.
End Case.
End SourceNestedFrameCase.
Print Assumptions SourceNestedFrameCase.frame.
