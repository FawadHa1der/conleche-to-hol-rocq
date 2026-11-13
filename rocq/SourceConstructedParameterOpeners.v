(** The recursive-call prefix uses the exact parameter variables opened by
    the accepted block pass, at their original zero-based positions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts SourcePassContextParameters SourceRecursorWitness
  InstalledMinorConstructor OpenSyntaxFacts.
Unset Implicit Arguments.
Module SourceConstructedParameterOpeners.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Theorem checked:length(genParams g)=genNumParams g /\
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty).
Proof.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _
    (NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result))as contextRun.
  assert(params:genParams g=ctxParams ctx).
  { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    exact(SourcePassContextParameters.checked _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)contextRun). }
  rewrite params;split.
  - destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)as[_[_[np[count _]]]].
    rewrite count,np;exact(eq_sym(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)).
  - destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ contextRun)as[cv[tail[member opened]]].
    intros i e selected;exact(proj2(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)i e selected).
Qed.
End Constructed.
End SourceConstructedParameterOpeners.
Print Assumptions SourceConstructedParameterOpeners.checked.
