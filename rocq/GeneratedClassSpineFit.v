(** A nonpoint graded application of the actual class signature recovers
    its raw prefix and index fits and major membership. No inverse of a
    tuple encoding, including an erased Prop tuple, is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor HoleMono FlatTeleAcc StoredLfpDatum
  SourceTargetClasses SourceCanonicalClasses SourceClassPoint GeneratedClassRecursorValue
  RecursiveHypothesis SemanticTelescopeSpine UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassSpineFit.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (prefix:list Expr)(phi:Name->nat)(base:nat->V)(boundAt:list V->V->V).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows).
Local Abbreviation psi:=(SourceCanonicalClasses.levels env rows phi).
Local Abbreviation member:=(SourceCanonicalClasses.member own blocks env p rows).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H cval env p rows phi base).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base).
Local Abbreviation point:=(SourceClassPoint.point C M own blocks env p rows phi).
Theorem fits:forall c f xs is x,
  length xs=length(FlatTelescopeAccessibility.readFields 0 prefix)->
  length is=length(StoredLfpDatum.indexFields(datum c)(member c)(psi c))->
  P.mem C f(GeneratedClassRecursorValue.type C M H own blocks cval env p rows prefix phi base boundAt c)->
  SpineModel.Slots f(xs++is++[x])->SpineModel.apps f(xs++is++[x])<>P.pt C M->
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs /\
  GeneratedClassRecursorValue.indexFit C M H own blocks cval env p rows phi base xs c is /\
  P.mem C x(P.app C M(carrier xs c)(point c is)).
Proof.
  intros c f xs is x prefixCount indexCount typed slots nonpoint.
  destruct(SemanticTelescopeSpine.piArgs_fit C M H cval env phi
    (FlatTelescopeAccessibility.readFields 0 prefix)base
    (fun xs=>GeneratedClassRecursorValue.typeAt C M H own blocks cval env p rows phi base boundAt xs c)
    f xs(is++[x])prefixCount slots nonpoint typed)as[prefixFit[remaining restTyped]].
  assert(restNonpoint:SpineModel.apps(SpineModel.apps f xs)(is++[x])<>P.pt C M)
    by(rewrite <-SpineModel.apps_append;exact nonpoint).
  destruct(SemanticTelescopeSpine.piArgs_fit C M H(StoredLfpDatum.frozenValues(datum c))
    (StoredLfpDatum.frozenEnv(datum c))(psi c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))(frame xs c)
    (fun is=>piV(P.app C M(carrier xs c)(point c is))
      (fun x=>boundAt xs(UnionRecursion.tagged C M c(point c is)x)))
    (SpineModel.apps f xs)is[x]indexCount remaining restNonpoint restTyped)as[indexFit[lastSlots majorType]].
  assert(lastNonpoint:SpineModel.apps(SpineModel.apps(SpineModel.apps f xs)is)[x]<>P.pt C M)
    by(rewrite <-SpineModel.apps_append;exact restNonpoint).
  destruct(@SpineModel.slots_typed_cons V ST(SpineModel.apps(SpineModel.apps f xs)is)x[]_ _
    lastSlots lastNonpoint majorType)as[majorFit rest].
  exact(conj prefixFit(conj indexFit majorFit)).
Qed.
End Fit.
End GeneratedClassSpineFit.
Print Assumptions GeneratedClassSpineFit.fits.
