"""SPIKE: the text of a few rustdoc pages."""
import html.parser, pathlib

class Text(html.parser.HTMLParser):
    def __init__(self):
        super().__init__()
        self.out, self.skip, self.main = [], 0, 0
    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "nav", "rustdoc-toolbar"): self.skip += 1
        if dict(attrs).get("id") == "main-content": self.main = 1
        if tag in ("section", "h1", "h2", "h3", "h4", "p", "pre", "li", "dt", "dd", "details", "div"): self.out.append("\n")
    def handle_endtag(self, tag):
        if tag in ("script", "style", "nav", "rustdoc-toolbar"): self.skip = max(0, self.skip - 1)
    def handle_data(self, data):
        if self.main and not self.skip: self.out.append(data)

base = pathlib.Path("target/doc/rarena_allocator/mem/spike")
for page in ("index", "trait.Config", "struct.LocalArena", "type.LocalHybridArena", "trait.ThreadArena", "trait.Engines"):
    f = base / f"{page}.html"
    print(f"=================== {page}")
    if not f.exists():
        print("missing"); continue
    t = Text(); t.feed(f.read_text())
    lines = [l.rstrip() for l in "".join(t.out).splitlines() if l.strip()]
    print("\n".join(lines[:150]))
