def parse_header_with_endpoint(raw):
    require(type(raw) is bytes, 'source bytes required')
    s = raw.decode('utf-8', errors='strict')
    require(not s.startswith('\ufeff'), 'BOM outside selected header grammar')

    def whitespace(pos):
        while pos < len(s):
            require(s[pos] != '\t', 'Lean header whitespace rejects tabs')
            if s[pos] in ' \r\n':
                pos += 1
            elif s.startswith('--', pos):
                end = s.find('\n', pos)
                pos = len(s) if end < 0 else end + 1
            elif s.startswith('/-', pos) and (not s.startswith(('/-!', '/--'), pos)):
                require(not s.startswith('/-/', pos), 'unselected ordinary comment opener')
                depth, pos = (1, pos + 2)
                while depth:
                    require(pos < len(s), 'unterminated header comment')
                    if s.startswith('/-', pos):
                        depth, pos = (depth + 1, pos + 2)
                    elif s.startswith('-/', pos):
                        depth, pos = (depth - 1, pos + 2)
                    else:
                        pos += 1
            else:
                require(not s[pos].isspace(), 'unselected Unicode header whitespace')
                break
        return pos

    def word(pos, value):
        if not s.startswith(value, pos):
            return None
        end = pos + len(value)
        require(end == len(s) or not (s[end].isalnum() or s[end] in "_'"), 'ambiguous keyword prefix outside selected grammar')
        return whitespace(end)
    pos = whitespace(0)
    nextpos = word(pos, 'module')
    is_module = nextpos is not None
    if is_module:
        pos = nextpos
    nextpos = word(pos, 'prelude')
    prelude = nextpos is not None
    if prelude:
        pos = nextpos
    imports = [] if prelude else [Import(('Init',), True, False, False), Import(('Init',), True, True, False)]
    while True:
        start = pos
        pub = word(pos, 'public')
        pos = pos if pub is None else pub
        meta = word(pos, 'meta')
        pos = pos if meta is None else meta
        imp = word(pos, 'import')
        if imp is None:
            pos = start
            break
        pos = imp
        all_ = word(pos, 'all')
        pos = pos if all_ is None else all_
        match = IDENT.match(s, pos)
        require(match is not None, 'unsupported imported module Name')
        end = match.end()
        require(end == len(s) or s[end].isspace() or s.startswith(('--', '/-'), end), 'unselected trailing import syntax')
        require(is_module or (pub is None and meta is None and (all_ is None)), 'import modifiers require module header')
        imports.append(Import(module_name(match.group()), pub is not None or not is_module, meta is not None, all_ is not None))
        pos = whitespace(end)
    return (Header(is_module, prelude, tuple(imports)), pos)
