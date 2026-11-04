(* Exact source pin-variant record represented by a fixed nested product:
   all 25 fields are present, including diagnostics and type pins. *)
open Con_leche;;
open Source_native;;
new_type_abbrev("nat_pin_set",`:num list#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))#(kexpr#(kexpr list)#((kname#kexpr)list))`);;
let SOURCE_NAT_PIN_CONSTRUCTOR = new_definition
 `source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins = (toolchain,(divPin,divProofs,divTypePins),(modPin,modProofs,modTypePins),(gcdPin,gcdProofs,gcdTypePins),(landPin,landProofs,landTypePins),(lorPin,lorProofs,lorTypePins),(xorPin,xorProofs,xorTypePins),(shiftLeftPin,shiftLeftProofs,shiftLeftTypePins),(shiftRightPin,shiftRightProofs,shiftRightTypePins))`;;
let SOURCE_NAT_PIN_TOOLCHAIN = new_definition `source_natPin_toolchain(ps:nat_pin_set)=FST ps`;;
let SOURCE_NAT_PIN_DIVPIN = new_definition `source_natPin_divPin(ps:nat_pin_set)=FST(FST(SND ps))`;;
let SOURCE_NAT_PIN_DIVPROOFS = new_definition `source_natPin_divProofs(ps:nat_pin_set)=FST(SND(FST(SND ps)))`;;
let SOURCE_NAT_PIN_DIVTYPEPINS = new_definition `source_natPin_divTypePins(ps:nat_pin_set)=SND(SND(FST(SND ps)))`;;
let SOURCE_NAT_PIN_MODPIN = new_definition `source_natPin_modPin(ps:nat_pin_set)=FST(FST(SND(SND ps)))`;;
let SOURCE_NAT_PIN_MODPROOFS = new_definition `source_natPin_modProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND ps))))`;;
let SOURCE_NAT_PIN_MODTYPEPINS = new_definition `source_natPin_modTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND ps))))`;;
let SOURCE_NAT_PIN_GCDPIN = new_definition `source_natPin_gcdPin(ps:nat_pin_set)=FST(FST(SND(SND(SND ps))))`;;
let SOURCE_NAT_PIN_GCDPROOFS = new_definition `source_natPin_gcdProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND(SND ps)))))`;;
let SOURCE_NAT_PIN_GCDTYPEPINS = new_definition `source_natPin_gcdTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND(SND ps)))))`;;
let SOURCE_NAT_PIN_LANDPIN = new_definition `source_natPin_landPin(ps:nat_pin_set)=FST(FST(SND(SND(SND(SND ps)))))`;;
let SOURCE_NAT_PIN_LANDPROOFS = new_definition `source_natPin_landProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND(SND(SND ps))))))`;;
let SOURCE_NAT_PIN_LANDTYPEPINS = new_definition `source_natPin_landTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND(SND(SND ps))))))`;;
let SOURCE_NAT_PIN_LORPIN = new_definition `source_natPin_lorPin(ps:nat_pin_set)=FST(FST(SND(SND(SND(SND(SND ps))))))`;;
let SOURCE_NAT_PIN_LORPROOFS = new_definition `source_natPin_lorProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND(SND(SND(SND ps)))))))`;;
let SOURCE_NAT_PIN_LORTYPEPINS = new_definition `source_natPin_lorTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND(SND(SND(SND ps)))))))`;;
let SOURCE_NAT_PIN_XORPIN = new_definition `source_natPin_xorPin(ps:nat_pin_set)=FST(FST(SND(SND(SND(SND(SND(SND ps)))))))`;;
let SOURCE_NAT_PIN_XORPROOFS = new_definition `source_natPin_xorProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND(SND(SND(SND(SND ps))))))))`;;
let SOURCE_NAT_PIN_XORTYPEPINS = new_definition `source_natPin_xorTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND(SND(SND(SND(SND ps))))))))`;;
let SOURCE_NAT_PIN_SHIFTLEFTPIN = new_definition `source_natPin_shiftLeftPin(ps:nat_pin_set)=FST(FST(SND(SND(SND(SND(SND(SND(SND ps))))))))`;;
let SOURCE_NAT_PIN_SHIFTLEFTPROOFS = new_definition `source_natPin_shiftLeftProofs(ps:nat_pin_set)=FST(SND(FST(SND(SND(SND(SND(SND(SND(SND ps)))))))))`;;
let SOURCE_NAT_PIN_SHIFTLEFTTYPEPINS = new_definition `source_natPin_shiftLeftTypePins(ps:nat_pin_set)=SND(SND(FST(SND(SND(SND(SND(SND(SND(SND ps)))))))))`;;
let SOURCE_NAT_PIN_SHIFTRIGHTPIN = new_definition `source_natPin_shiftRightPin(ps:nat_pin_set)=FST(SND(SND(SND(SND(SND(SND(SND(SND ps))))))))`;;
let SOURCE_NAT_PIN_SHIFTRIGHTPROOFS = new_definition `source_natPin_shiftRightProofs(ps:nat_pin_set)=FST(SND(SND(SND(SND(SND(SND(SND(SND(SND ps)))))))))`;;
let SOURCE_NAT_PIN_SHIFTRIGHTTYPEPINS = new_definition `source_natPin_shiftRightTypePins(ps:nat_pin_set)=SND(SND(SND(SND(SND(SND(SND(SND(SND(SND ps)))))))))`;;
let SOURCE_WF_DECL = new_definition
 `source_divModDeclPin ps c =
  if c=natDivName then source_natPin_divPin ps else
  if c=source_natGcdName then source_natPin_gcdPin ps else
  if c=source_natLandName then source_natPin_landPin ps else
  if c=source_natLorName then source_natPin_lorPin ps else
  if c=source_natXorName then source_natPin_xorPin ps else
  if c=source_natShiftLeftName then source_natPin_shiftLeftPin ps else
  if c=source_natShiftRightName then source_natPin_shiftRightPin ps else
  source_natPin_modPin ps`;;
let SOURCE_WF_PROOFS = new_definition
 `source_divModCertProofs ps c =
  if c=natDivName then source_natPin_divProofs ps else
  if c=source_natGcdName then source_natPin_gcdProofs ps else
  if c=source_natLandName then source_natPin_landProofs ps else
  if c=source_natLorName then source_natPin_lorProofs ps else
  if c=source_natXorName then source_natPin_xorProofs ps else
  if c=source_natShiftLeftName then source_natPin_shiftLeftProofs ps else
  if c=source_natShiftRightName then source_natPin_shiftRightProofs ps else
  source_natPin_modProofs ps`;;
let SOURCE_WF_TYPES = new_definition
 `source_divModTypePins ps c =
  if c=natDivName then source_natPin_divTypePins ps else
  if c=source_natGcdName then source_natPin_gcdTypePins ps else
  if c=source_natLandName then source_natPin_landTypePins ps else
  if c=source_natLorName then source_natPin_lorTypePins ps else
  if c=source_natXorName then source_natPin_xorTypePins ps else
  if c=source_natShiftLeftName then source_natPin_shiftLeftTypePins ps else
  if c=source_natShiftRightName then source_natPin_shiftRightTypePins ps else
  source_natPin_modTypePins ps`;;
let SOURCE_TYPE_PIN_STORED = new_definition
 `source_typePinStored env n=match Env_find env n with SOME ci -> cv_type(toConstantVal ci) | NONE -> ESort LZero`;;
let SOURCE_TYPE_PIN_SOME = prove
 (`!env n ci. Env_find env n=SOME ci ==> source_typePinStored env n=cv_type(toConstantVal ci)`,
  SIMP_TAC[SOURCE_TYPE_PIN_STORED]);;
let SOURCE_TYPE_PIN_NONE = prove
 (`!env n. Env_find env n=NONE ==> source_typePinStored env n=ESort LZero`,
  SIMP_TAC[SOURCE_TYPE_PIN_STORED]);;
let SOURCE_WF_SELECTORS = prove
 (`!ps.
source_divModDeclPin ps natDivName=source_natPin_divPin ps /\
  source_divModCertProofs ps natDivName=source_natPin_divProofs ps /\
  source_divModTypePins ps natDivName=source_natPin_divTypePins ps /\
  source_divModDeclPin ps natModName=source_natPin_modPin ps /\
  source_divModCertProofs ps natModName=source_natPin_modProofs ps /\
  source_divModTypePins ps natModName=source_natPin_modTypePins ps /\
  source_divModDeclPin ps source_natGcdName=source_natPin_gcdPin ps /\
  source_divModCertProofs ps source_natGcdName=source_natPin_gcdProofs ps /\
  source_divModTypePins ps source_natGcdName=source_natPin_gcdTypePins ps /\
  source_divModDeclPin ps source_natLandName=source_natPin_landPin ps /\
  source_divModCertProofs ps source_natLandName=source_natPin_landProofs ps /\
  source_divModTypePins ps source_natLandName=source_natPin_landTypePins ps /\
  source_divModDeclPin ps source_natLorName=source_natPin_lorPin ps /\
  source_divModCertProofs ps source_natLorName=source_natPin_lorProofs ps /\
  source_divModTypePins ps source_natLorName=source_natPin_lorTypePins ps /\
  source_divModDeclPin ps source_natXorName=source_natPin_xorPin ps /\
  source_divModCertProofs ps source_natXorName=source_natPin_xorProofs ps /\
  source_divModTypePins ps source_natXorName=source_natPin_xorTypePins ps /\
  source_divModDeclPin ps source_natShiftLeftName=source_natPin_shiftLeftPin ps /\
  source_divModCertProofs ps source_natShiftLeftName=source_natPin_shiftLeftProofs ps /\
  source_divModTypePins ps source_natShiftLeftName=source_natPin_shiftLeftTypePins ps /\
  source_divModDeclPin ps source_natShiftRightName=source_natPin_shiftRightPin ps /\
  source_divModCertProofs ps source_natShiftRightName=source_natPin_shiftRightProofs ps /\
  source_divModTypePins ps source_natShiftRightName=source_natPin_shiftRightTypePins ps`,
  REWRITE_TAC(SOURCE_WF_DECL::SOURCE_WF_PROOFS::SOURCE_WF_TYPES::source_native_name_rewrites));;
let SOURCE_NAT_PIN_FIELDS = prove
 (`!toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins.
  source_natPin_toolchain(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=toolchain /\
  source_natPin_divPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=divPin /\
  source_natPin_modPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=modPin /\
  source_natPin_gcdPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=gcdPin /\
  source_natPin_landPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=landPin /\
  source_natPin_lorPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=lorPin /\
  source_natPin_xorPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=xorPin /\
  source_natPin_shiftLeftPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftLeftPin /\
  source_natPin_shiftRightPin(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftRightPin /\
  source_natPin_divProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=divProofs /\
  source_natPin_modProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=modProofs /\
  source_natPin_gcdProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=gcdProofs /\
  source_natPin_landProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=landProofs /\
  source_natPin_lorProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=lorProofs /\
  source_natPin_xorProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=xorProofs /\
  source_natPin_shiftLeftProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftLeftProofs /\
  source_natPin_shiftRightProofs(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftRightProofs /\
  source_natPin_divTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=divTypePins /\
  source_natPin_modTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=modTypePins /\
  source_natPin_gcdTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=gcdTypePins /\
  source_natPin_landTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=landTypePins /\
  source_natPin_lorTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=lorTypePins /\
  source_natPin_xorTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=xorTypePins /\
  source_natPin_shiftLeftTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftLeftTypePins /\
  source_natPin_shiftRightTypePins(source_mkNatPinSet toolchain divPin modPin gcdPin landPin lorPin xorPin shiftLeftPin shiftRightPin divProofs modProofs gcdProofs landProofs lorProofs xorProofs shiftLeftProofs shiftRightProofs divTypePins modTypePins gcdTypePins landTypePins lorTypePins xorTypePins shiftLeftTypePins shiftRightTypePins)=shiftRightTypePins`,
  REWRITE_TAC[SOURCE_NAT_PIN_CONSTRUCTOR;SOURCE_NAT_PIN_TOOLCHAIN;SOURCE_NAT_PIN_DIVPIN;SOURCE_NAT_PIN_MODPIN;SOURCE_NAT_PIN_GCDPIN;SOURCE_NAT_PIN_LANDPIN;SOURCE_NAT_PIN_LORPIN;SOURCE_NAT_PIN_XORPIN;SOURCE_NAT_PIN_SHIFTLEFTPIN;SOURCE_NAT_PIN_SHIFTRIGHTPIN;SOURCE_NAT_PIN_DIVPROOFS;SOURCE_NAT_PIN_MODPROOFS;SOURCE_NAT_PIN_GCDPROOFS;SOURCE_NAT_PIN_LANDPROOFS;SOURCE_NAT_PIN_LORPROOFS;SOURCE_NAT_PIN_XORPROOFS;SOURCE_NAT_PIN_SHIFTLEFTPROOFS;SOURCE_NAT_PIN_SHIFTRIGHTPROOFS;SOURCE_NAT_PIN_DIVTYPEPINS;SOURCE_NAT_PIN_MODTYPEPINS;SOURCE_NAT_PIN_GCDTYPEPINS;SOURCE_NAT_PIN_LANDTYPEPINS;SOURCE_NAT_PIN_LORTYPEPINS;SOURCE_NAT_PIN_XORTYPEPINS;SOURCE_NAT_PIN_SHIFTLEFTTYPEPINS;SOURCE_NAT_PIN_SHIFTRIGHTTYPEPINS;FST;SND]);;
let SOURCE_NAT_PIN_REBUILD = prove
 (`!ps:nat_pin_set. source_mkNatPinSet (source_natPin_toolchain ps) (source_natPin_divPin ps) (source_natPin_modPin ps) (source_natPin_gcdPin ps) (source_natPin_landPin ps) (source_natPin_lorPin ps) (source_natPin_xorPin ps) (source_natPin_shiftLeftPin ps) (source_natPin_shiftRightPin ps) (source_natPin_divProofs ps) (source_natPin_modProofs ps) (source_natPin_gcdProofs ps) (source_natPin_landProofs ps) (source_natPin_lorProofs ps) (source_natPin_xorProofs ps) (source_natPin_shiftLeftProofs ps) (source_natPin_shiftRightProofs ps) (source_natPin_divTypePins ps) (source_natPin_modTypePins ps) (source_natPin_gcdTypePins ps) (source_natPin_landTypePins ps) (source_natPin_lorTypePins ps) (source_natPin_xorTypePins ps) (source_natPin_shiftLeftTypePins ps) (source_natPin_shiftRightTypePins ps)=ps`,
  REWRITE_TAC[SOURCE_NAT_PIN_CONSTRUCTOR;SOURCE_NAT_PIN_TOOLCHAIN;SOURCE_NAT_PIN_DIVPIN;SOURCE_NAT_PIN_MODPIN;SOURCE_NAT_PIN_GCDPIN;SOURCE_NAT_PIN_LANDPIN;SOURCE_NAT_PIN_LORPIN;SOURCE_NAT_PIN_XORPIN;SOURCE_NAT_PIN_SHIFTLEFTPIN;SOURCE_NAT_PIN_SHIFTRIGHTPIN;SOURCE_NAT_PIN_DIVPROOFS;SOURCE_NAT_PIN_MODPROOFS;SOURCE_NAT_PIN_GCDPROOFS;SOURCE_NAT_PIN_LANDPROOFS;SOURCE_NAT_PIN_LORPROOFS;SOURCE_NAT_PIN_XORPROOFS;SOURCE_NAT_PIN_SHIFTLEFTPROOFS;SOURCE_NAT_PIN_SHIFTRIGHTPROOFS;SOURCE_NAT_PIN_DIVTYPEPINS;SOURCE_NAT_PIN_MODTYPEPINS;SOURCE_NAT_PIN_GCDTYPEPINS;SOURCE_NAT_PIN_LANDTYPEPINS;SOURCE_NAT_PIN_LORTYPEPINS;SOURCE_NAT_PIN_XORTYPEPINS;SOURCE_NAT_PIN_SHIFTLEFTTYPEPINS;SOURCE_NAT_PIN_SHIFTRIGHTTYPEPINS;PAIR]);;
let source_nat_wf_pins_theorems = [
 "SOURCE_NAT_PIN_FIELDS",SOURCE_NAT_PIN_FIELDS;
 "SOURCE_NAT_PIN_REBUILD",SOURCE_NAT_PIN_REBUILD;
 "SOURCE_TYPE_PIN_SOME",SOURCE_TYPE_PIN_SOME;
 "SOURCE_TYPE_PIN_NONE",SOURCE_TYPE_PIN_NONE;
 "SOURCE_WF_SELECTORS",SOURCE_WF_SELECTORS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF PINS VERIFIED] %s\n%!" name) source_nat_wf_pins_theorems;;
