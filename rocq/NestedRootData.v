(** Ordered constructor data from the complete source positivity proof.
    Normalized fields and results are retained from the actual executed
    telescope, including nested kinds. No flat-kind guard is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootData.
Import BlockInstallation BlockPositivity NestedPositivity.
Record Datum:=mkDatum{source:ConstantVal;arity:nat;crest:Expr;kinds:list NestFieldKind;fields:list Expr;result:Expr}.
Definition default:=mkDatum(mkConstantVal NAnon[] (ESort LZero))0(ESort LZero)[][](ESort LZero).
Definition Checked ops env ctx holes d:=
  Name_nodup(cv_lparams(source d))=true/\
  nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
    (instantiateLevels(cv_lparams(source d))(map LParam(ctxLps ctx))(cv_type(source d)))=Some(crest d)/\
  exists ty sv trees,opInfer ops env(hiAt ctx 0)(crest d)=ret ty/\opEnsureSort ops env(hiAt ctx 0)ty=ret sv/\
    PosD ops env ctx(tele[](hiAt ctx 0)(arity d)0(crest d)(kinds d)(fields d)(result d))trees/\
    existsb(fun i=>negb(kindOrdinary(nth i(kinds d)Ordinary))&&structUsedLater(closeTelescope(fields d)(hiAt ctx 0)(result d))0 i)(seq 0(arity d))=false/\
    nestResHead(result d)=true/\
    forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)e))(getAppArgs(result d))=true.
Definition Matches ops env ctx holes ca d:=source d=fst ca/\arity d=snd ca/\Checked ops env ctx holes d.
Theorem group:forall ops env ctx holes cs trees,
  PosD ops env ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs)trees->
  exists data,Forall2(Matches ops env ctx holes)cs data.
Proof.
  intros ops env ctx holes cs;induction cs as[|[cv nf]cs ih];intros trees deriv.
  - exists[];constructor.
  - inversion deriv;subst.
    destruct(ih _ H17)as[data matching].
    exists(mkDatum cv nf crest0 ks nds cur::data);constructor;[|exact matching].
    split;[reflexivity|split;[reflexivity|]].
    split;[exact H8|split;[exact H10|]].
    exists ty,sv,ts;repeat split;assumption.
Qed.
Theorem groups:forall ops env ctx holes css forests,
  Forall2(fun cs trees=>PosD ops env ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs)trees)css forests->
  exists data,Forall2(Forall2(Matches ops env ctx holes))css data.
Proof.
  intros ops env ctx holes css forests deriv;induction deriv.
  - exists[];constructor.
  - destruct(group ops env ctx holes x y H)as[row matching];destruct IHderiv as[data rows].
    exists(row::data);constructor;assumption.
Qed.
Definition record ctx d:=nestCtorNf ctx[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(source d)(fields d)(result d).
Theorem recorded:forall ops env ctx holes cs data table,
  Forall2(Matches ops env ctx holes)cs data->
  NestedPosRecords.CtorsRec ops env ctx table[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs->
  forall d,In d data->In(record ctx d)table.
Proof.
  intros ops env ctx holes cs data table matching;induction matching;intros records d inside;[contradiction|].
  destruct inside as[<-|inside].
  - destruct H as[equal[count[unique[crest_run[ty[sv[trees[infer[sort[deriv rest]]]]]]]]]].
    unfold record;rewrite equal.
    apply(records x(or_introl eq_refl)(crest y)(kinds y)(fields y)(result y)trees).
    + rewrite <-equal;exact crest_run.
    + rewrite <-count;exact deriv.
  - refine(IHmatching _ d inside).
    intros ca member;apply records;right;exact member.
Qed.
End NestedRootData.
Print Assumptions NestedRootData.groups.
