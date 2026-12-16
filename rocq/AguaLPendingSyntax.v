(** Interpret the actual handles of a linked pending record in its
    prepared heap. The two readbacks below are deliberately separated:
    raw string literals are UTF-8 bytes, and the rich declaration contains
    the corresponding decoded syntax. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle
  AguaLArenaNamePhysicalView AguaLArenaExprPhysical AguaLFrontNameMeaning
  AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly
  AguaLFrontDeclRowMeaning AguaLFrontApplyDeclCode AguaLFrontFullDeclarationRow
  AguaLFrontAllFileFast AguaLPreparedSourceRows AguaLDlpCopy AguaLErecCiWrites
  AguaLEnvRec AguaLEnvRecCi AguaLEnvInstallValue AguaLInstallDeferred
  AguaLPendingDecode AguaLPendingPhaseB AguaLPendingDecodedCalls
  AguaLPendingSuffix AguaLPendingPhysicalBounds AguaLPendingRowPersistent
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingLinked.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaNamePhysicalView
  AguaLArenaExprPhysical AguaLFrontNameMeaning AguaLFrontUtf8Syntax
  AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning
  AguaLFrontApplyDeclCode AguaLFrontFullDeclarationRow AguaLFrontAllFileFast
  AguaLPreparedSourceRows AguaLDlpCopy AguaLErecCiWrites AguaLEnvRec
  AguaLEnvRecCi AguaLEnvInstallValue AguaLPendingDecode AguaLPendingPhaseB
  AguaLPendingDecodedCalls AguaLPendingSuffix AguaLPendingRowPersistent
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingLinked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSyntax.

Local Opaque W U decode encode mask32 declWord preparedDecls decPend decodeExpr decodeConstant.

Definition raw_read levels m group header body :=
  FrontNameMeaning m (encode (cvName (cv group))) (cv_name header) /\
  Forall2 (FrontNameMeaning m) (map (@encode NameKind) (cvLevels (cv group))) (cv_lparams header) /\
  FullExpressionReadback levels m (encode (cvType (cv group))) (cv_type header) /\
  FullExpressionReadback levels m (encode (jv group)) body.

Lemma recover k h : U h < hmodulus -> @encode k (decode (mask32 h)) = h.
Proof.
  intro Small. rewrite (AguaLPendingPhysicalBounds.mask h Small).
  exact (encode_decode k h Small).
Qed.

Lemma name_word m h n : FrontNameMeaning m h n -> @encode NameKind (decode (mask32 h)) = h.
Proof.
  intro Read. destruct (AguaLPendingRowPersistent.name _ _ _ Read) as [node View].
  unfold physicalNameView in View. destruct (U h <? hmodulus) eqn:Fit; [|discriminate].
  apply recover. apply Z.ltb_lt. exact Fit.
Qed.

Lemma expr_word levels m h e :
  FullExpressionReadback levels m h e -> @encode ExprKind (decode (mask32 h)) = h.
Proof.
  intro Read. destruct (AguaLPendingRowPersistent.expression _ _ _ _ Read) as [node View].
  unfold physicalExprView in View. destruct (U h <? hmodulus) eqn:Fit; [|discriminate].
  apply recover. apply Z.ltb_lt. exact Fit.
Qed.

Lemma level_words m hs ns :
  Forall2 (FrontNameMeaning m) hs ns ->
  map (@encode NameKind) (map (@decode NameKind) (map mask32 hs)) = hs.
Proof.
  intro Names. induction Names as [|h n hs ns Read Rest IH].
  - reflexivity.
  - cbn [map]. rewrite (name_word _ _ _ Read), IH. reflexivity.
Qed.

Lemma handle_readback levels m i vk header body :
  ConstantWordsMeaning levels m (declarationRow m i) header ->
  FullExpressionReadback levels m (declWord m i 6) body ->
  raw_read levels m (installedGroup m i vk) header body.
Proof.
  intros [Name [Parameters TypeRead]] Value.
  rewrite (row_words m i) in Name, Parameters, TypeRead.
  cbn [nth] in Name, Parameters, TypeRead.
  unfold raw_read, installedGroup, headerAt, valueAt, levelArgs.
  cbn [cv cvName cvLevels cvType jv].
  rewrite (name_word _ _ _ Name), (level_words _ _ _ Parameters),
    (expr_word _ _ _ _ TypeRead), (expr_word _ _ _ _ Value).
  exact (conj Name (conj Parameters (conj TypeRead Value))).
Qed.

Definition shape vk header body d :=
  match vk with
  | Defn => exists hint, d = DeclDefn header body hint
  | Thm => d = DeclThm header body
  | OpaqueValue => d = DeclOpaque header body
  end.

Lemma form_kind vk ci code header body height fields d :
  DeclarationForm header body height fields d ->
  AguaLInstallDeferred.Tagged (hd (W 0) fields) ci code vk ->
  shape vk header body d.
Proof.
  intros Form Tag. destruct Form; cbn [hd] in Tag;
    destruct Tag as [(T & _ & _ & ->)|[(T & _ & _ & ->)|(T & _ & _ & ->)]];
    apply (f_equal U) in T; rewrite !U_W in T; try discriminate;
    cbn [shape]; first [reflexivity|eexists; reflexivity].
Qed.

Definition same_form vk header body raw richHeader richBody d :=
  match vk with
  | Defn => exists hint, raw = DeclDefn header body hint /\ d = DeclDefn richHeader richBody hint
  | Thm => raw = DeclThm header body /\ d = DeclThm richHeader richBody
  | OpaqueValue => raw = DeclOpaque header body /\ d = DeclOpaque richHeader richBody
  end.

Lemma rich_form vk header body raw d :
  shape vk header body raw -> decodeDeclaration raw = Some d ->
  exists richHeader richBody,
    decodeConstant header = Some richHeader /\ decodeExpr body = Some richBody /\
    same_form vk header body raw richHeader richBody d.
Proof.
  destruct vk; cbn [shape]; [intros [hint ->]|intros ->|intros ->].
  all: intro Read; cbn [decodeDeclaration] in Read.
  all: destruct (decodeConstant header) as [h|] eqn:H; [|discriminate].
  all: cbn [optionBind] in Read.
  all: destruct (decodeExpr body) as [e|] eqn:E; [|discriminate].
  all: injection Read as D; subst d; exists h,e.
  all: split; [first [exact H|reflexivity]|].
  all: split; [first [exact E|reflexivity]|].
  all: cbn [same_form];
    first [split; reflexivity|eexists; split; reflexivity].
Qed.

Definition represents levels m group raw d :=
  exists header body richHeader richBody,
    raw_read levels m group header body /\
    decodeConstant header = Some richHeader /\ decodeExpr body = Some richBody /\
    cv_name richHeader = cv_name header /\ cv_lparams richHeader = cv_lparams header /\
    decodeExpr (cv_type header) = Some (cv_type richHeader) /\
    same_form (vgKind group) header body raw richHeader richBody d.

Theorem from_row levels m raw i d vk ci code :
  Row levels m raw i d ->
  AguaLInstallDeferred.Tagged (declWord m (W (Z.of_nat i)) 1) ci code vk ->
  exists declaration, nth_error raw i = Some declaration /\
    represents levels m (installedGroup m (W (Z.of_nat i)) vk) declaration d.
Proof.
  intros (declaration & At & Decode & Full) Tag.
  set (index := W (Z.of_nat i)) in *.
  exists declaration. split; [exact At|].
  pose proof (value_tag _ _ _ _ Tag) as Has.
  destruct Full as [Ordinary|(infos & params & lower & _ & Permanent & _)].
  - destruct Ordinary as [(header & body & Constant & Form & Body) _].
    rewrite (row_words m index) in Form, Body. cbn [nth] in Form, Body.
    pose proof (form_kind vk ci code _ _ _ _ _ Form Tag) as Shape.
    destruct (rich_form _ _ _ _ _ Shape Decode) as (h & e & H & E & Same).
    exists header,body,h,e.
    split; [exact (handle_readback _ _ _ _ _ _ Constant (Body Has))|].
    split; [exact H|]. split; [exact E|].
    destruct (decode_constant_metadata _ _ H) as [Name [Params Ty]].
    exact (conj Name (conj Params (conj Ty Same))).
  - destruct Permanent as (base0 & count & param & Words & _).
    rewrite row_words in Words. apply (f_equal (hd (W 0))) in Words. cbn [hd] in Words.
    rewrite Words in Has. unfold declHasValue in Has. rewrite U_W in Has. discriminate.
Qed.

Open Scope nat_scope.
Definition QueueSyntax input m count queue :=
  exists user levels start raw,
    Parsed input user /\ SourceRows user levels (heap start) raw /\
    Closed (heap start) /\ List.length queue = Z.to_nat (U count) /\
    forall j, j < List.length queue ->
      let pc := nth j queue defaultPending in
      let i := pos pc in
      exists d declaration g v,
        j <= i < List.length (preparedDecls user) /\
        nth_error (preparedDecls user) i = Some d /\ nth_error raw i = Some declaration /\
        decodeDeclaration declaration = Some d /\
        represents levels (heap start) (vg pc) declaration d /\
        vis pc = Z.to_nat (U v) /\ Stored m j g (W (Z.of_nat i)) v /\ Later m j i /\
        decPend m j = Some pc /\
        (forall last, PendingRun m count last -> DecodedCall m j pc).

Theorem syntax input m count queue :
  Linked input m count queue -> QueueSyntax input m count queue.
Proof.
  intros (user & levels & start & raw & acc & folded & Rest). cbv beta zeta in Rest.
  destruct Rest as (Parse & Rows & Flag & _ & _ & _ & Len & _ & All).
  exists user,levels,start,raw.
  split; [exact Parse|]. split; [exact Rows|]. split; [exact Flag|]. split; [exact Len|].
  intros j Inside. rewrite Len in Inside.
  destruct (All j Inside) as (i & d & g & v & fuel & s & returned & mid & vk & c & x & ws &
    Rank & _ & At & RowAt & Entry & Strict & _ & _ & Issued & _ & _ & Final & Nth & Check).
  destruct Issued as (ci & code & _ & _ & _ & _ & _ & _ & _ & Tag & _).
  destruct (from_row _ _ _ _ _ _ _ _ RowAt Tag) as (declaration & Source & Read).
  destruct RowAt as (decl & AtDecl & Decode & _). rewrite Source in AtDecl.
  injection AtDecl as Same. subst decl.
  cbv beta zeta. rewrite Nth. exists d,declaration,g,v.
  split; [exact Rank|]. split; [exact At|]. split; [exact Source|]. split; [exact Decode|].
  split; [exact Read|]. split; [reflexivity|]. split; [exact Entry|]. split; [exact Strict|].
  exact (conj Final Check).
Qed.

End AguaLPendingSyntax.
Print Assumptions AguaLPendingSyntax.from_row.
Print Assumptions AguaLPendingSyntax.syntax.
