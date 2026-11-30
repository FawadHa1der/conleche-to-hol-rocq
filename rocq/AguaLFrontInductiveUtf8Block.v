(** Whole source block reconstruction commutes with UTF-8 interpretation;
    accepted rich inductive declarations have a complete raw predecessor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State
 AguaLFrontInductiveUtf8Lookup AguaLFrontInductiveUtf8Reconstruct AguaLFrontInductiveUtf8Info AguaLFrontInductiveUtf8Validation AguaLFrontInductiveInstallSource.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State
 AguaLFrontInductiveUtf8Lookup AguaLFrontInductiveUtf8Reconstruct AguaLFrontInductiveUtf8Info AguaLFrontInductiveUtf8Validation AguaLFrontInductiveInstallSource.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Block.
Theorem block_decodes left right:
 (forall i,ExportC.name left i=ExportC.name right i)->
 (forall i,ResultShape(fun a b=>decodeExpr a=Some b)(ExportC.expr left i)(ExportC.expr right i))->forall tys cts rcs params,
 ResultShape(fun a b=>decodeDeclaration a=Some b)(ExportC.indBlockOf left tys cts rcs params)(ExportC.indBlockOf right tys cts rcs params).
Proof.
 intros Names Exprs tys cts rcs params.
 unfold ExportC.indBlockOf;change(ResultShape(fun a b=>decodeDeclaration a=Some b)
 (ExportC.bind(ExportC.mapM(typeInfoOf left)tys)(fun types=>ExportC.bind(ExportC.mapM(ctorInfoOf left)cts)(fun ctors=>ExportC.bind(ExportC.mapM(recInfoOf left)rcs)(fun recs=>inr(DeclInd(types++ctors++recs)params)))))
 (ExportC.bind(ExportC.mapM(typeInfoOf right)tys)(fun types=>ExportC.bind(ExportC.mapM(ctorInfoOf right)cts)(fun ctors=>ExportC.bind(ExportC.mapM(recInfoOf right)rcs)(fun recs=>inr(DeclInd(types++ctors++recs)params)))))).
 eapply result_bind_shape;[exact(mapM_shapes _ _ (fun a b=>decodeInfo a=Some b)(type_info_decodes left right Names Exprs)tys)|].
 intros types decodedTypes Types;eapply result_bind_shape;[exact(mapM_shapes _ _ (fun a b=>decodeInfo a=Some b)(ctor_info_decodes left right Names Exprs)cts)|].
 intros ctors decodedCtors Ctors;eapply result_bind_shape;[exact(mapM_shapes _ _ (fun a b=>decodeInfo a=Some b)(rec_info_decodes left right Names Exprs)rcs)|].
 intros recs decodedRecs Recs;cbn[ResultShape decodeDeclaration].
 assert(All:Forall2(fun a b=>decodeInfo a=Some b)(types++ctors++recs)(decodedTypes++decodedCtors++decodedRecs)).
 { apply Forall2_app;[exact Types|apply Forall2_app;assumption]. }
 rewrite(option_map_forall _ _ _ All);reflexivity.
Qed.
Theorem inductive_declaration_decodes raw rich:Utf8State raw rich->forall tys cts rcs,
 ResultShape(fun a b=>decodeDeclaration a=Some b)(ExportC.declOf(ExportC.stateLk raw)(DRInd tys cts rcs))(ExportC.declOf(ExportC.stateLk rich)(DRInd tys cts rcs)).
Proof.
 intros Utf8 tys cts rcs;cbn[ExportC.declOf];rewrite(utf8_validation raw rich Utf8).
 destruct(ExportC.validateInd(ExportC.stateLk rich)tys cts rcs)as[error|[ordered params]];cbn[ExportC.bind ResultShape fst snd];[reflexivity|].
 apply block_decodes.
 - exact(proj1(state_lookup_shapes raw rich Utf8)).
 - intro index;apply table_lookup_decodes;exact(utf8_exprs raw rich Utf8).
Qed.
Theorem accepted_inductive_raw raw rich tys cts rcs decoded:Utf8State raw rich->
 ExportC.declOf(ExportC.stateLk rich)(DRInd tys cts rcs)=inr decoded->
 exists declaration,ExportC.declOf(ExportC.stateLk raw)(DRInd tys cts rcs)=inr declaration/\decodeDeclaration declaration=Some decoded.
Proof.
 intros Utf8 Rich;pose proof(inductive_declaration_decodes raw rich Utf8 tys cts rcs)as Related;rewrite Rich in Related.
 destruct(ExportC.declOf(ExportC.stateLk raw)(DRInd tys cts rcs))as[error|declaration];[contradiction|].
 exists declaration;split;[reflexivity|exact Related].
Qed.
End AguaLFrontInductiveUtf8Block.
Print Assumptions AguaLFrontInductiveUtf8Block.accepted_inductive_raw.
