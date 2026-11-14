(** End-to-end unrestricted semantic endpoint for actual modular Fast parsing
    and source chunk control, followed by the concrete memoized checker.
    Semantic foundations retain their explicit metatheory parameters. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
 Frontend ExportC ExportLocated ExportFastDriver BlockInstall HoleAcc CoreKnot NatWfChecks
 SourceCheckDecl SourcePreparation SourceFoundation SourceStoredFoundation SourceSignedFoundation
 SourceCapableFoundation SourceCompleteFold SourceCompleteFalse SourceFastFrontend
 SourcePreludeParse CachedConcreteFrontend CachedGeneralFrontend SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteFast.
Import BlockInstallation.
Local Opaque SourceFastFrontend.run ExportFastDriver.parseChunks SourcePreludeParse.declarations
 ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted:forall chunks out,SourceFastFrontend.run mode pins chunks=inr out->
 length(concatBytes chunks)<ExportLocated.addressSpace/\
 exists st fuel(model:EnvModel out),ExportFastDriver.parseChunks chunks=inr st/\
 SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins
   (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=ret out/\
 inhabited(SourceCapableFoundation.State C M H out model)/\
 SourceFoundation.Holds C M H out model/\
 forall cv value,cv_type cv=EConst falseName[]->
   ~In(DeclThm cv value)(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)).
Proof.
 intros chunks out success;destruct(SourceFastFrontend.accepted mode pins chunks out success)as[bounded[st[parsed checked]]].
 change(CachedConcreteFrontend.declarations mode pins(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=inr out)in checked.
 destruct(CachedGeneralFrontend.declarations mode pins _ out checked)as[fuel[pure rest]].
 destruct(SourceCompleteFold.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ out pure)as[model[state]].
 split;[exact bounded|exists st,fuel,model;split;[exact parsed|split;[exact pure|split;[constructor;exact state|split]]]].
 - exact(SourceStoredFoundation.foundation C M H out model
     (SourceSignedFoundation.stored C M H out model(SourceCapableFoundation.signed C M H out model state))).
 - exact(SourceCompleteFalse.fold_no_false C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ Env_empty
     (@EnvModel_empty V ST)out(SourceCapableFoundation.empty C M H)pure).
Qed.
Theorem model_exists:forall chunks out,SourceFastFrontend.run mode pins chunks=inr out->inhabited(Model out).
Proof. intros chunks out success;destruct(accepted chunks out success)as[bounded[st[fuel[model rest]]]];constructor;exact(Model_of_EnvModel model). Qed.
Theorem no_false_constant:forall chunks out ci,SourceFastFrontend.run mode pins chunks=inr out->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros chunks out ci success inside ty;destruct(accepted chunks out success)as[bounded[st[fuel[model rest]]]].
 destruct(@em_mem V ST out model ci inside(fun _=>0)(fun _=>empty))as[denoted member].
 rewrite ty in denoted,member;cbn[WellDenoted interp]in denoted,member.
 destruct denoted as[fc[found levels]];rewrite found in member;rewrite(@em_false_empty V ST out model fc _ found)in member.
 exact(not_mem_empty member).
Qed.
Theorem checker:forall chunks out,SourceFastFrontend.run mode pins chunks=inr out->
 exists model:EnvModel out,forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros chunks out success;destruct(accepted chunks out success)as[bounded[st[fuel[model[parsed[pure[state[foundation nofalse]]]]]]]].
 exists model;exact(SourceFoundation.cached C M H out model foundation).
Qed.
Lemma result_error{A B}(result:A+B):(forall value,result=inr value->False)->exists reason,result=inl reason.
Proof. destruct result as[reason|value];intro impossible;[eauto|exfalso;apply(impossible value);reflexivity]. Qed.
Theorem parsed_false_rejected:forall chunks st cv value,
 ExportFastDriver.parseChunks chunks=inr st->In(DeclThm cv value)(st_decls st)->cv_type cv=EConst falseName[]->
 exists reason,SourceFastFrontend.run mode pins chunks=inl reason.
Proof.
 intros chunks st cv value parsed member ty;apply result_error;intros out run.
 destruct(accepted chunks out run)as[bounded[st'[fuel[model[parsed'[pure[state[foundation nofalse]]]]]]]].
 rewrite parsed in parsed';inversion parsed';subst st'.
 exfalso;apply(nofalse cv value ty);exact(SourcePreparation.keeps SourcePreludeParse.declarations(st_decls st)_ member).
Qed.
End Foundation.
End SourceCompleteFast.
Print Assumptions SourceCompleteFast.accepted.
Print Assumptions SourceCompleteFast.no_false_constant.
Print Assumptions SourceCompleteFast.checker.
Print Assumptions SourceCompleteFast.parsed_false_rejected.
