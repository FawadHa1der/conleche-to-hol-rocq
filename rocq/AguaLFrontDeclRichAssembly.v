(** Classified original declaration fields reconstruct the complete rich
    declaration, with UTF-8 interpretation of both its type and body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words
 AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclAcceptedMetadata.
Import ListNotations ScanTypes X64Words AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclAcceptedMetadata.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclRichAssembly.
Definition DeclarationCvResult L record cv:Prop:=match record with
 |DRAx c _|DRDef c _ _ _|DRThm c _|DROpaque c _ _|DRQuot c _=>ExportC.cvOf L c=inr cv
 |_=>False end.
Definition DeclarationBodyResult L record raw rich:Prop:=match record with
 |DRDef _ i _ _|DRThm _ i|DROpaque _ i _=>ExportC.expr L i=inr rich/\decodeExpr raw=Some rich
 |_=>True end.
Inductive DeclarationForm(cv:ConstantVal)(value:Expr)(height:word):list word->Declaration->Prop:=
| FormAxiom:DeclarationForm cv value height[W 1;W 0](DeclAxiom cv)
| FormDefinition hint h:HintWords hint height h->DeclarationForm cv value height[W 2;hint](DeclDefn cv value h)
| FormTheorem:DeclarationForm cv value height[W 3;W 0](DeclThm cv value)
| FormOpaque:DeclarationForm cv value height[W 4;W 0](DeclOpaque cv value)
| FormQuotient code q:QuotientWords code q->DeclarationForm cv value height[W 5;code](DeclQuot q cv).
Lemma declaration_form_slots cv value height values declaration:
 DeclarationForm cv value height values declaration->
 DeclarationForm cv value height[hd(W 0)values;hd(W 0)(tl values)]declaration.
Proof. intro Form;destruct Form;cbn[hd tl];constructor;assumption. Qed.
Theorem classified_rich_declaration L hint height record values cv decodedCv value decodedValue:
 ClassifiedMetadata hint height record values->DeclarationCvResult L record decodedCv->
 decodeConstant cv=Some decodedCv->DeclarationBodyResult L record value decodedValue->
 exists declaration decoded,ExportC.declOf L record=inr decoded/\
 decodeDeclaration declaration=Some decoded/\DeclarationForm cv value height values declaration.
Proof.
 intros Classified Cv DecodeCv Body;destruct Classified as[c|c v h Hint|c v|c v|c text code q Code Text];
 cbn[DeclarationCvResult]in Cv;cbn[DeclarationBodyResult]in Body.
 - exists(DeclAxiom cv),(DeclAxiom decodedCv);split.
   + cbn[ExportC.declOf];rewrite Cv;reflexivity.
   + split;[cbn[decodeDeclaration];rewrite DecodeCv;reflexivity|constructor].
 - destruct Body as[Read Decode];exists(DeclDefn cv value(hintOfRecord h)),(DeclDefn decodedCv decodedValue(hintOfRecord h));split.
   + cbn[ExportC.declOf];rewrite Cv;cbn[ExportC.bind].
     change(ExportC.bind(ExportC.expr L v)(fun vl=>inr(DeclDefn decodedCv vl(hintOfRecord h)))=
       inr(DeclDefn decodedCv decodedValue(hintOfRecord h))).
     rewrite Read;reflexivity.
   + split;[cbn[decodeDeclaration];rewrite DecodeCv;cbn[optionBind];rewrite Decode;reflexivity|constructor;exact Hint].
 - destruct Body as[Read Decode];exists(DeclThm cv value),(DeclThm decodedCv decodedValue);split.
   + cbn[ExportC.declOf];rewrite Cv;cbn[ExportC.bind];rewrite Read;reflexivity.
   + split;[cbn[decodeDeclaration];rewrite DecodeCv;cbn[optionBind];rewrite Decode;reflexivity|constructor].
 - destruct Body as[Read Decode];exists(DeclOpaque cv value),(DeclOpaque decodedCv decodedValue);split.
   + cbn[ExportC.declOf];rewrite Cv;cbn[ExportC.bind];rewrite Read;reflexivity.
   + split;[cbn[decodeDeclaration];rewrite DecodeCv;cbn[optionBind];rewrite Decode;reflexivity|constructor].
 - subst text;exists(DeclQuot q cv),(DeclQuot q decodedCv);split.
   + destruct q;try contradiction;cbn[ExportC.declOf];rewrite Cv;reflexivity.
   + split;[cbn[decodeDeclaration];rewrite DecodeCv;reflexivity|constructor;exact Code].
Qed.
End AguaLFrontDeclRichAssembly.
Print Assumptions AguaLFrontDeclRichAssembly.classified_rich_declaration.
