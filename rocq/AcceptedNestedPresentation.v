(** An actual accepted unrestricted block constructs its former and
    constructor models and reusable family presentations in one witness.
    This is the stage consumed by generated-recursion construction; it
    does not claim the final recursor/table model has already been built. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceSignedContext StoredCoverageTransport StoredContainerGrowth
  NestedConstructorConstruction NestedStoredDatum NestedStoredPresentation NestedSignedContext.
Unset Implicit Arguments.
Module AcceptedNestedPresentation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel np:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(out:Env).
Hypothesis shape:InductiveBlocks.blockShape np decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock(CoreKnot.opsAt mode fuel)env decl raw=ret out.
Theorem checked:exists q(result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out),
  let ctx:=NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result in
  let middle:=NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result in
  let env2:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)in
  SourceModelExtension.Holds env(em_cval old)env2(em_cval middle) /\
  NestedStoredPresentation.Built C M H env2(em_cval middle)
    (NestedStoredDatum.datum C M H env old mode fuel decl raw q out result) /\
  StoredContainerGrowth.ConstructorNames env2 /\
  forall target,(forall n,ctxFind target n=Env_find env2 n)->
    inhabited(SourceSignedContext.Holds C M H env2(em_cval middle)target).
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[closed[unique[q[pass tail]]]].
  destruct(NestedConstructorConstruction.constructed C M H TupleExt TreeMeta OccChoice env old prior mode fuel np decl raw out
    shape verified accepted q pass)as[result built].
  exists q,result;cbn zeta;split.
  - exact(NestedSignedContext.growth C M H env old mode fuel decl raw q out result).
  - split.
    + exact(NestedStoredPresentation.constructed C M H env old mode fuel np decl raw q out result shape prior verified TupleExt OccChoice TreeMeta).
    + split.
      * exact(proj1(NestedSignedContext.complete C M H env old mode fuel np decl raw q out result shape prior)).
      * intros target find;constructor;exact(NestedSignedContext.context C M H env old mode fuel np decl raw q out result
          shape prior verified TupleExt OccChoice TreeMeta target find).
Qed.
End Accepted.
End AcceptedNestedPresentation.
Print Assumptions AcceptedNestedPresentation.checked.
