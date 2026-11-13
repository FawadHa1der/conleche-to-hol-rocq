(** Finish the actual accepted nested block after its generated recursor
    model. The table run is recovered from the same source execution;
    every assigned constant value and old readable projection survives. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  BlockHoleFacts CoreKnot NestedPassFacts NestedConstructorConstruction
  SourceTableModel SourceModelExtension EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRecursorTableModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Variable recs:list(ConstantVal*(TargetMajor*list Expr)).
Hypothesis generated:genRecCheck(CoreKnot.opsAt mode fuel)envC(passShape q)
  (blockNestedBit(passShape q)(passKinds q))(passParams q)(passTable q)(passReading q)
  (passClasses q)(passFormers q)decl=ret recs.
Local Abbreviation recEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Local Abbreviation entries:=(combine(InductiveBlocks.bs_members(passShape q))(combine(passCtors q)(passSorts q))).
Theorem tables:checkBlockTables(passShape q)entries recEnv=ret out.
Proof.
  pose proof(NestedConstructorConstruction.tail C M H env old mode fuel decl raw q out result)as tail.
  destruct(checkBlockTail_run _ _ _ _ tail)as[rows[actual[indices[run tables]]]].
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result)as source.
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _
    (NestedPassFacts.context _ _ _ _ _ _ _ source)))))as count.
  rewrite <-count in run,tables;rewrite generated in run;inversion run;subst actual;exact tables.
Qed.
Variable recursor:EnvModel recEnv.
Definition model:EnvModel out:=SourceTableModel.checked(passShape q)entries recEnv out tables recursor.
Theorem values:em_cval model=em_cval recursor.
Proof. reflexivity. Qed.
Theorem extension:SourceModelExtension.Holds recEnv(em_cval recursor)out(em_cval model).
Proof.
  rewrite values;apply SourceModelExtension.tables.
  - exact(checkBlockTables_constants _ _ _ _ tables).
  - exact(SourceTableModel.batch_projections _ _ _ _ tables).
Qed.
Theorem middle_extension:EnvironmentGrowth.Grows envC(em_cval middle)recEnv(em_cval recursor)->
  SourceModelExtension.Holds envC(em_cval middle)out(em_cval model).
Proof. intro growth;exact(SourceModelExtension.trans _ _ _ _ _ _(SourceModelExtension.grows _ _ _ _ growth)extension). Qed.
End Constructed.
End NestedRecursorTableModel.
Print Assumptions NestedRecursorTableModel.model.
Print Assumptions NestedRecursorTableModel.middle_extension.
