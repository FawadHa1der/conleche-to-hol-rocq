(** Typed actual former/constructor values for the accepted flat-block
    carrier. The independent result-index fit is the remaining typing
    obligation of the checked constructor return, not a model premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity SpineModel FlatPosMono HoleMono HoleAcc HoleFrame IndexedCtor IndexedCtorAccess HoleFitAcc
  FlatTeleAcc FlatBlockAccess InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedInductiveValues.
Module FB:=FlatBlockAccessibility.
Module IV:=InductiveValues.
Module HF:=MemberHoleFrames.
Module IC:=IndexedConstructors.
Module IA:=IndexedConstructorAccess.
Module HM:=HoleMonotonicity.
Module HA:=HoleAccessibility.
Module FT:=FlatTelescopeAccessibility.
Module T:=Tuples.
Module A:=Accessibility.
Import BlockInstallation BlockPositivity FlatPositivityMono.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FB.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(HF.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FB.fields ctx data).
Local Abbreviation results:=(FB.results ctx data).
Definition carrier:=IC.carrier C M H cval env phi w k u indices frame fields results.
Definition former m:=HF.holeVal C M H cval env phi u ids params carrier m.
Definition constructor m j:=IV.constructorValue C M H cval env phi w k u indices frame fields results m j.
Definition constructorTy m j:=IV.constructorType C M H cval env phi w k u indices frame fields results m j.
Theorem former_mem:forall m,m<k -> former m ∈ IV.piFields C M H cval env phi params(ids m)(fun _=>typeU w).
Proof. intros m hm;apply(IV.formerValue_mem C M H cval env phi w k);[apply(T.lfpTuple_mem C M H)|exact hm]. Qed.
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k ->forall d,In d(data m)->FB.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k ->forall d,In d(data m)->Scoped(hiAt ctx 0)(FB.datumCrest d).
Hypothesis graded:forall m,m<k ->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FB.datumCrest d).
Hypothesis sized:forall m,m<k ->forall d,In d(data m)->FT.FieldsBoundOn C M H cval env phi w rel(FT.readFields(hiAt ctx 0)(FB.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name ->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HA.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(A.BT V)).
Theorem constructor_mem:forall m j,m<k ->j<length(fields m)->
  (forall xs,HM.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
    IC.indexValue C M H cval env phi(u m)(HM.consList xs(frame carrier))(nth j(results m)[]) ∈ indices m)->
  constructor m j ∈ constructorTy m j.
Proof.
  apply(IV.constructorValue_mem C M H cval env phi w k u indices frame fields results).
  - exact(FB.accepted_operator_closed C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized former_arity OccChoice TupleExt TreeMeta).
  - eapply(IA.fitAcc_mono C M H cval env phi w k u indices frame fields results).
    exact(FB.accepted_fields_fitAcc C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized former_arity OccChoice).
  - apply(IC.operator_maps C M H).
    exact(FB.accepted_fields_bound C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized).
Qed.
Theorem constructor_app:forall m j xs,HM.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
  SpineModel.apps(constructor m j)xs=IC.injection C M w j xs.
Proof. intros;apply(IV.constructorValue_app C M H cval env phi);assumption. Qed.
End Derived.
End AcceptedInductiveValues.
Print Assumptions AcceptedInductiveValues.constructor_mem.
