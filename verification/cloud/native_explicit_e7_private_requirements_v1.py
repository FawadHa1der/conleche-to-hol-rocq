"""Pure E7 full-private source requirements; no loader or runtime validator.

Authority: selected Environment.lean importModulesCore/read*PartsOfMod bodies.
The caller must separately authenticate source/header and compiled metadata.
"""

class E7SourceError(ValueError):
    pass


def require(value, message):
    if not value:
        raise E7SourceError(message)


def exact_booleans(value, keys):
    require(type(value) is dict and set(value) == set(keys), 'closed flag record')
    require(all(type(value[k]) is bool for k in keys), 'primitive boolean flags')


def root_state(module_header, load_ir_sig=False):
    require(type(module_header) is bool and module_header is False,
            'only the frozen non-module external audit root')
    require(type(load_ir_sig) is bool and load_ir_sig is False,
            'source frontend lane, not leanir')
    return {'importAll': True, 'isExported': False, 'needsData': True,
            'needsIRTrans': False}


def validate_source_header(module_header, imports):
    """Additional frontend guard over the frozen parser's owned-source result.

    Parser.Module.parseHeader rejects public+all on a module-system import.
    The earlier fast-header helper has a wider accepted subset; E7 must not
    silently promote that helper result into a valid frontend header.
    """
    require(type(module_header) is bool and type(imports) is list,
            'source header Bool and ordered imports required')
    for item in imports:
        require(type(item) is dict and set(item) == {'name', 'exported', 'meta', 'all'},
                'closed source import record')
        require(type(item['name']) is str and item['name'], 'source module name')
        require(all(type(item[k]) is bool for k in ('exported', 'meta', 'all')),
                'primitive source import flags')
        require(not (module_header and item['exported'] and item['all']),
                'frontend rejects public import all')
    return {'source_header_frontend_modifier_check': True,
            'actual_frontend_execution': False, 'runtime_acceptance': False,
            'proof_acceptance': False, 'full_port_complete': False}


def private_import_step(parent, edge):
    """Literal specialization of the selected go formulas at globalLevel=private.

    At the root and every subsequent edge importAll/needsData remain true;
    every import's data and all-phase IR are requirements, irrespective of its
    exported/meta/all annotations. Meta reachability is still retained exactly.
    """
    exact_booleans(parent, ('importAll', 'isExported', 'needsData', 'needsIRTrans'))
    exact_booleans(edge, ('isExported', 'isMeta', 'importAll'))
    require(parent['importAll'] is True and parent['needsData'] is True and
            parent['isExported'] is False, 'private-root invariant required')
    needs_data = parent['needsData'] and (edge['isExported'] or parent['importAll'])
    import_all = True or (parent['importAll'] and edge['importAll'])
    exported = parent['isExported'] and edge['isExported']
    ir_trans = parent['needsIRTrans'] or (needs_data and edge['isMeta'])
    needs_ir = ir_trans or import_all or True
    return {'importAll': import_all, 'isExported': exported, 'needsData': needs_data,
            'needsIRTrans': ir_trans, 'needsIR': needs_ir,
            'irPhases': 'all' if import_all else 'comptime' if ir_trans else 'runtime'}


def companion_requirements(module_header):
    """Source-required roles, never actual file presence or selected providers.

    readIRPartsOfMod permits an absent ir.sig and then returns no parts.
    E7's complete-private/IR audit therefore imposes an additional refusal for
    a source-declared module lacking that required IR pair; the loader alone
    does not establish the audit's full companion requirement.
    """
    require(module_header is None or type(module_header) is bool,
            'source header primitive Bool or unresolved')
    common = {'actual_provider': None, 'actual_companion_bytes': None,
              'actual_companion_hashes': None, 'runtime_acceptance': False,
              'proof_acceptance': False, 'full_port_complete': False,
              'compiled_header_and_import_correspondence_required': True,
              'same_selected_olean_stem_for_all_companions_required': True}
    if module_header is None:
        return dict(common, status='missing_source_header', olean_parts=None,
                    ir_parts=None, full_private_requirement=True)
    if module_header:
        return dict(common, status='source_module_requirements',
                    olean_parts=['olean', 'olean.server', 'olean.private'],
                    ir_parts=['ir.sig', 'ir'],
                    loader_allows_absent_ir_sig=True,
                    E7_audit_refuses_absent_required_ir_pair=True)
    return dict(common, status='legacy_source_requires_separate_IR_presence_account',
                olean_parts=['olean'], ir_parts=None,
                ir_sig_presence_observation_required=True,
                if_ir_sig_present_ordered_parts=['ir.sig', 'ir'],
                legacy_irData_uses_mainModule=True)
