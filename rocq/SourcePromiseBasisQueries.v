(** Actual basis and quotient installation as deferred-query programs.
    Pinned Eq is checked first for quotient basis; every duplicate test
    then sees preceding local pushes. Full diagnostics and unchanged
    cached state are preserved, including non-type quotient no-ops. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax BlockInstall SourceIndex SourceIndexBelow SourcePins SourceCanon
 SourceBasisStage CachedBasisStage CachedState DisplayName SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBasis
 SourcePromiseQueryProgram SourcePromiseDiagnosticGuards SourcePromiseLocalIndex.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseBasisQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseDiagnosticGuards.
Module L:=SourcePromiseLocalIndex.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Definition Result:=R.Result(list ConstantInfo).
Definition finish fe state(result:Result):R.Result(SourceIndex.Indexed*CachedState.CState):=match result with
 |inl error=>inl error|inr added=>inr(L.extend fe added,state)end.
Definition one added ci:Q.Program Result:=Q.bind(option ConstantInfo)Result(L.find added(ci_name ci))(fun found=>
 Q.ret Result(R.bind(R.guard(negb(isSome found))Invalid DuplicateName
 (SourceDiagnosticBasis.text("duplicate declaration "%string)++DisplayName.render(ci_name ci)))(fun _=>R.ret(ci::added)))).
Fixpoint many added declarations:Q.Program Result:=match declarations with
 |[]=>Q.ret Result(R.ret added)|ci::rest=>G.bind(list ConstantInfo)(list ConstantInfo)(one added ci)(fun next=>many next rest)end.
Definition prerequisite added kind:Q.Program bool:=match kind with
 |BasisQuot=>Q.bind(option ConstantInfo)bool(L.find added eqName)(fun found=>Q.ret bool(match found with
   |Some ci=>ci_eqb ci BasisSyntax.eqRaw|None=>false end))
 |_=>Q.ret bool true end.
Definition check added kind:Q.Program Result:=Q.bind bool Result(prerequisite added kind)(fun supported=>
 G.bind unit(list ConstantInfo)(G.pure unit(R.guard supported Unsupported MissingContainer
 (SourceDiagnosticBasis.text("quotient basis requires the pinned Eq basis"%string))))
 (fun _=>many added(SourceBasisStage.declarations kind))).
Definition quotient added kind cv:Q.Program Result:=if SourcePins.quotPinHit kind cv then
 match kind with QType=>check added BasisQuot|_=>Q.ret Result(R.ret added)end
 else Q.ret Result(R.fail Unsupported FormerTelescope(SourceDiagnosticBasis.mismatch kind)).
Definition sound added cv:Q.Program Result:=if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw then Q.ret Result(R.ret added)
 else Q.ret Result(R.fail Unsupported FormerTelescope(SourceDiagnosticBasis.text("quotient soundness axiom mismatch"%string))).
Theorem one_source fe added ci state:SourceIndexBelow.Below fe->
 SourceDiagnosticBasis.one(L.extend fe added)ci state=
 finish fe state(Q.interpret Result(one added ci)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intro Good;unfold one;rewrite Q.bind_interpret,L.exact by exact Good.
 unfold SourceDiagnosticBasis.one,S.bind,S.lift,S.ret;cbn[Q.interpret].
 destruct(negb(isSome(SourceIndex.find(L.extend fe added)(ci_name ci))));reflexivity.
Qed.
Theorem many_source declarations fe:SourceIndexBelow.Below fe->forall added state,
 SourceDiagnosticBasis.many(L.extend fe added)declarations state=
 finish fe state(Q.interpret Result(many added declarations)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intro Good;induction declarations as[|ci rest IH];intros added state;[reflexivity|].
 change(S.bind(SourceDiagnosticBasis.one(L.extend fe added)ci)(fun next=>SourceDiagnosticBasis.many next rest)state=
 finish fe state(G.Q.interpret(G.R.Result(list ConstantInfo))(G.bind(list ConstantInfo)(list ConstantInfo)(one added ci)(fun next=>many next rest))
 (SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(G.bind_exact(list ConstantInfo)(list ConstantInfo)(one added ci)(fun next=>many next rest)
 (SourceIndex.find fe)(SourceIndex.rawTable fe));unfold S.bind.
 rewrite(one_source fe added ci state Good).
 set(answer:=Q.interpret Result(one added ci)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
 change(R.bind(finish fe state answer)(fun p=>SourceDiagnosticBasis.many(fst p)rest(snd p))=
 finish fe state(R.bind answer(fun next=>Q.interpret Result(many next rest)(SourceIndex.find fe)(SourceIndex.rawTable fe)))).
 destruct answer as[error|next];
 cbn[finish R.bind fst snd];[reflexivity|apply IH].
Qed.
Theorem prerequisite_source fe added kind:SourceIndexBelow.Below fe->
 Q.interpret bool(prerequisite added kind)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedBasisStage.prerequisite(L.extend fe added)kind.
Proof. intro Good;destruct kind;try reflexivity;unfold prerequisite;rewrite Q.bind_interpret,L.exact by exact Good;reflexivity. Qed.
Theorem check_source fe added kind state:SourceIndexBelow.Below fe->
 SourceDiagnosticBasis.check(L.extend fe added)kind state=
 finish fe state(Q.interpret Result(check added kind)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intro Good;unfold check,SourceDiagnosticBasis.check;rewrite Q.bind_interpret,prerequisite_source by exact Good.
 set(test:=R.guard(CachedBasisStage.prerequisite(L.extend fe added)kind)Unsupported MissingContainer
 (SourceDiagnosticBasis.text("quotient basis requires the pinned Eq basis"%string))).
 change(S.bind(S.lift test)(fun _=>SourceDiagnosticBasis.many(L.extend fe added)(SourceBasisStage.declarations kind))state=
 finish fe state(G.Q.interpret(G.R.Result(list ConstantInfo))
 (G.bind unit(list ConstantInfo)(G.pure unit test)(fun _=>many added(SourceBasisStage.declarations kind)))
 (SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(G.bind_exact unit(list ConstantInfo)(G.pure unit test)(fun _=>many added(SourceBasisStage.declarations kind))
 (SourceIndex.find fe)(SourceIndex.rawTable fe)).
 change(S.bind(S.lift test)(fun _=>SourceDiagnosticBasis.many(L.extend fe added)(SourceBasisStage.declarations kind))state=
 finish fe state(R.bind test(fun _=>Q.interpret Result(many added(SourceBasisStage.declarations kind))(SourceIndex.find fe)(SourceIndex.rawTable fe)))).
 destruct test as[error|value];cbn[S.bind S.lift R.bind R.ret finish fst snd];[reflexivity|apply many_source;exact Good].
Qed.
Theorem quotient_source fe added kind cv state:SourceIndexBelow.Below fe->
 SourceDiagnosticBasis.quotient(L.extend fe added)kind cv state=
 finish fe state(Q.interpret Result(quotient added kind cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof. intro Good;unfold quotient,SourceDiagnosticBasis.quotient;destruct(SourcePins.quotPinHit kind cv);[destruct kind;try reflexivity;apply check_source;exact Good|reflexivity]. Qed.
Theorem sound_source fe added cv state:SourceDiagnosticBasis.sound(L.extend fe added)cv state=
 finish fe state(Q.interpret Result(sound added cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof. unfold sound,SourceDiagnosticBasis.sound;destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw);reflexivity. Qed.
End SourcePromiseBasisQueries.
Print Assumptions SourcePromiseBasisQueries.check_source.
Print Assumptions SourcePromiseBasisQueries.quotient_source.
