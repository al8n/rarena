"""SPIKE: the text of a few rustdoc pages."""
import html.parser
import pathlib


class Text(html.parser.HTMLParser):
  def __init__(self):
    super().__init__()
    self.out, self.skip, self.main = [], 0, 0

  def handle_starttag(self, tag, attrs):
    if tag in ('script', 'style', 'nav', 'rustdoc-toolbar'):
      self.skip += 1
    if dict(attrs).get('id') == 'main-content':
      self.main = 1
    if tag in ('section', 'h1', 'h2', 'h3', 'h4', 'p', 'pre', 'li', 'dt', 'dd', 'details', 'div'):
      self.out.append('\n')

  def handle_endtag(self, tag):
    if tag in ('script', 'style', 'nav', 'rustdoc-toolbar'):
      self.skip = max(0, self.skip - 1)

  def handle_data(self, data):
    if self.main and not self.skip:
      self.out.append(data)


base = pathlib.Path('target/doc/rarena_allocator/mem/spike')
for page, most in (('struct.LocalArena', 90), ('struct.SyncArena', 70), ('trait.ArenaHandle', 45), ('struct.EpochView', 30)):
  f = base / f'{page}.html'
  print(f'=================== {page}')
  if not f.exists():
    print('missing')
    continue
  t = Text()
  t.feed(f.read_text())
  print('\n'.join([l.rstrip() for l in ''.join(t.out).splitlines() if l.strip()][:most]))
