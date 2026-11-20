(** Full source text for Installed.installHeaderC/installValueGuardsC,
    including string-support/sorryAx/unknown-name precedence. The same
    indexed predicates are executed once and erasure is the checked driver. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex CachedGuards CachedIndexedInference
 CachedIndexedValues CoreLiteralGuards DisplayName ScanTypes SourceDiagnosticResult.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticGuards.
Module R:=SourceDiagnosticResult.
Definition text:=ScanTypes.bytes.
Definition named prefix cv:=text prefix++DisplayName.render(cv_name cv).
Definition unresolved fe location e:R.Error:=
 if negb(CachedIndexedInference.strLitSupportedF fe)&&CoreLiteralGuards.hasStrLit e then
 R.mkError(mkBlockError Unsupported UnresolvedConstant)(text("string literals before the String support declarations"%string))
 else if InductiveBlocks.mentionsAnyConst[sorryAxName]e then
 R.mkError(mkBlockError Unsupported UnresolvedConstant)(text("use of the sorryAx axiom in "%string)++location)
 else R.mkError(mkBlockError Invalid UnresolvedConstant)(text("unknown constant in "%string)++location).
Definition resolve fe location e:R.Result unit:=if CachedGuards.constsResolveFP fe e then R.ret tt else inl(unresolved fe location e).
Definition header fe cv:R.Result unit:=
 R.bind(R.guard(negb(isSome(SourceIndex.find fe(cv_name cv))))Invalid DuplicateName(named("duplicate declaration "%string)cv))(fun _=>
 R.bind(R.guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName(named("reserved basis name "%string)cv))(fun _=>
 R.bind(R.guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels(named("duplicate universe parameters in "%string)cv))(fun _=>
 R.bind(R.guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable(named("loose bound variable in type of "%string)cv))(fun _=>
 R.bind(R.guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable(named("unexpected free variable in type of "%string)cv))(fun _=>
 R.bind(R.guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel(named("undeclared universe parameter in type of "%string)cv))(fun _=>
 resolve fe(named("type of "%string)cv)(cv_type cv))))))).
Definition value fe cv val:R.Result unit:=
 R.bind(R.guard(looseBVarsBounded 0 val)Invalid LooseVariable(named("loose bound variable in value of "%string)cv))(fun _=>
 R.bind(R.guard(negb(hasFvar val))Invalid FreeVariable(named("unexpected free variable in value of "%string)cv))(fun _=>
 R.bind(R.guard(allLevelParamsDefined(cv_lparams cv)val)Invalid UndeclaredLevel(named("undeclared universe parameter in value of "%string)cv))(fun _=>
 resolve fe(named("value of "%string)cv)val))).
Theorem unresolved_tag fe location e:R.tag(unresolved fe location e)=mkBlockError(CachedIndexedValues.unresolved fe e)UnresolvedConstant.
Proof.
 unfold unresolved,CachedIndexedValues.unresolved.
 destruct(negb(CachedIndexedInference.strLitSupportedF fe)&&CoreLiteralGuards.hasStrLit e),
 (InductiveBlocks.mentionsAnyConst[sorryAxName]e);reflexivity.
Qed.
Theorem resolve_erase fe location e:R.erase(resolve fe location e)=
 guard(CachedGuards.constsResolveFP fe e)(CachedIndexedValues.unresolved fe e)UnresolvedConstant.
Proof. unfold resolve,guard;destruct(CachedGuards.constsResolveFP fe e);[reflexivity|cbn[R.erase];rewrite unresolved_tag;reflexivity]. Qed.
Theorem header_erase fe cv:R.erase(header fe cv)=CachedIndexedValues.header fe cv.
Proof. unfold header,CachedIndexedValues.header;repeat rewrite R.erase_bind;repeat rewrite R.erase_guard;rewrite resolve_erase;reflexivity. Qed.
Theorem value_erase fe cv val:R.erase(value fe cv val)=CachedIndexedValues.valueGuards fe cv val.
Proof. unfold value,CachedIndexedValues.valueGuards;repeat rewrite R.erase_bind;repeat rewrite R.erase_guard;rewrite resolve_erase;reflexivity. Qed.
End SourceDiagnosticGuards.
Print Assumptions SourceDiagnosticGuards.header_erase.
Print Assumptions SourceDiagnosticGuards.value_erase.
